#!/usr/bin/env python3
"""
Zelva-style 2.5D/3D animated Shorts factory (daily, unattended, 2 videos per run).

Single-file pipeline. The five skills are embedded as executable logic:
  threejs-animation -> ThreeJSStageBuilder (r186 AnimationMixer/KeyframeTracks/morphs/SkeletonUtils/Timer)
  shot-director     -> ShotDirectorPlanner (3 clocks, beat grid, 6-layer shots, 22 sealed moves, safe zones)
  webapp-testing    -> PlaywrightRenderHarness (server lifecycle, console traps, networkidle, probes)
  watch             -> VideoWatchAuditor (Gemini Files API watch, no-silent-fallback local frames)
  rea-video         -> ReaVideoQualityGate (6-pillar audit, score, one repair cycle)

Gemini model chain (override with GEMINI_MODELS, comma separated, tried in order):
  gemini-4-carbon -> gemini-4-neon -> gemini-4-hydrogen -> gemini-3.8-flash -> gemini-2.5-flash
Every call runs at high effort (thinking budget maxed, temperature 1.0 for ideation).
"""
from __future__ import annotations

import argparse
import asyncio
import base64
import difflib
import functools
import http.server
import io
import json
import logging
import math
import os
import re
import secrets
import shutil
import socketserver
import subprocess
import sys
import tempfile
import threading
import time
import wave
import zlib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

import numpy as np
import requests
from pydantic import BaseModel, ConfigDict, Field

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)-7s | %(message)s", datefmt="%H:%M:%S")
log = logging.getLogger("zelva")

SR = 48000
FPS = 30
OUT_W, OUT_H = 1080, 1920
GEMINI_BASE = "https://generativelanguage.googleapis.com"

# ----------------------------------------------------------------------------------------------
# Static creative data
# ----------------------------------------------------------------------------------------------
PILLARS = {
    "A": "Forgotten Historical Betrayals & Power Reversals",
    "B": "Untold True Survival & Impossible Rescue Feats",
    "C": "Historical Geniuses & Their Catastrophic Blunders",
    "D": "Shocking True Origin Stories Hidden in Plain Sight",
    "E": "Forgotten Humanitarian & Medical Miracles",
    "F": "Timeless Ancient Folklore & Poetic-Justice Parables",
}
ERAS = ["Ancient Antiquity 3000-500 BCE", "Classical Empires 500 BCE-500 CE", "Medieval & Silk Road 500-1450",
        "Age of Sail & Exploration 1450-1700", "Enlightenment & Early Modern 1700-1850", "Victorian & Frontier 1850-1910",
        "World Wars & Interwar 1910-1945", "Cold War & Space Age 1945-1989", "Late 20th Century 1990-2005",
        "Timeless World Folklore Parable"]
REGIONS = ["East Asia", "South Asia", "Middle East & Persia", "Sub-Saharan Africa", "Mediterranean & Balkans",
           "Northern & Western Europe", "Eastern Europe & Russia", "North America", "Latin America & Caribbean",
           "Oceania & Open Ocean"]
TWISTS = ["Clever Underdog Outsmarts Tyrant", "Hubris Backfires Catastrophically", "Impossible Engineering Improvisation",
          "Forgotten Ordinary Heroic Sacrifice", "Bizarre Legal or Tactical Loophole", "Hidden Origin Behind Famous Symbol",
          "Silent Loyalty vs. Ruthless Betrayal", "Accidental Breakthrough Under Crisis"]
ROLES = ["humble craftsman", "junior engineer", "disgraced soldier", "clever merchant", "ship navigator", "village judge",
         "obscure scientist", "prisoner", "messenger", "orphan or apprentice"]

# keyword tuples: a candidate is blocked if ALL keywords of any tuple appear in its text
ZELVA_ORIGINAL_BLOCKLIST = [
    ("sultan", "dogs"), ("advisor", "hunting dogs"), ("michael iii",), ("basil the macedonian",), ("newton", "south sea"),
    ("south sea bubble",), ("balmis",), ("smallpox", "orphan"), ("pistol pete",), ("frank eaton",), ("bonnie vale",),
    ("herbert hoover", "mine"), ("oklahoma state", "mascot"),
]
OVERUSED_CLICHE_BLOCKLIST = ["cleopatra", "julius caesar", "titanic", "chernobyl", "amelia earhart", "emu war",
                             "trojan horse", "napoleon's rabbits", "napoleon rabbits", "pompeii", "salem witch"]

PALETTES = {
    1: dict(name="Royal Night & Torchlight", sky="#1A4DB3", shadow="#162C5B", warm="#F06449", gold="#F2B830", accent="#2B6E7D", skin="#E88B84"),
    2: dict(name="Desert Ochre & Flooded Abyss", sky="#D95D39", shadow="#133C4A", warm="#F79D65", gold="#F4C06F", accent="#2D4059", skin="#E8A07A"),
    3: dict(name="Georgian Amber & Midnight Indigo", sky="#1D2D50", shadow="#2B1B17", warm="#E07A5F", gold="#F6BD60", accent="#F5E6C8", skin="#E8A593"),
    4: dict(name="Ocean Sunset & Lantern Warmth", sky="#3D405B", shadow="#1D4E89", warm="#F28482", gold="#FFB703", accent="#F7EDE2", skin="#EBA58F"),
}
STYLE_SUFFIX = ("European bande dessinee retro 2.5D comic animation frame in Moebius and Ligne Claire style, crisp hand-inked "
                "variable-width black outlines, flat two-tone cel shading with subtle crosshatched ink lines on faces and hands, "
                "rosy blushed cheeks and nose, expressive caricatured proportions, dramatic complementary lighting with hard cel "
                "shadows, vibrant saturated colors, clean 9:16 vertical composition, zero text, zero watermarks, zero speech "
                "bubbles, zero photorealistic blur")

VOICE_MAP = {"NARRATOR": "orion", "VILLAIN_DEEP": "draco", "ELDER_WISE": "odysseus", "HERO_GRITTY": "apollo",
             "WOMAN_WARM": "athena", "CHILD_OR_YOUTH": "aurora"}
EDGE_VOICE = {"NARRATOR": "en-US-AndrewMultilingualNeural", "VILLAIN_DEEP": "en-US-BrianNeural",
              "ELDER_WISE": "en-GB-RyanNeural", "HERO_GRITTY": "en-US-GuyNeural", "WOMAN_WARM": "en-US-AriaNeural",
              "CHILD_OR_YOUTH": "en-US-AnaNeural"}
GEMINI_TTS_VOICE = {"NARRATOR": "Charon", "VILLAIN_DEEP": "Fenrir", "ELDER_WISE": "Algieba", "HERO_GRITTY": "Orus",
                    "WOMAN_WARM": "Kore", "CHILD_OR_YOUTH": "Leda"}

BASIC_MOVES = ["static_hold", "dolly_push_in", "dolly_pull_out", "truck_left", "truck_right", "pedestal_up", "pedestal_down",
               "pan_left", "pan_right", "tilt_up", "tilt_down", "zoom_in_optical"]
ADV_MOVES = ["crane_rise_reveal", "crane_drop_descent", "orbit_arc_left", "orbit_arc_right", "whip_pan_transition",
             "dolly_zoom_vertigo", "handheld_tension", "low_track_chase", "overhead_pullback", "parallax_depth_drift"]
MOVES = BASIC_MOVES + ADV_MOVES
LATERAL = {"truck_left", "truck_right", "pan_left", "pan_right", "orbit_arc_left", "orbit_arc_right"}
VERTICAL_FRIENDLY = ["tilt_up", "pedestal_up", "crane_rise_reveal", "dolly_push_in", "dolly_pull_out", "overhead_pullback",
                     "pedestal_down", "tilt_down", "parallax_depth_drift"]
LATERAL_TO_VERT = {"truck_left": "pedestal_up", "truck_right": "pedestal_down", "pan_left": "tilt_up", "pan_right": "tilt_down",
                   "orbit_arc_left": "dolly_push_in", "orbit_arc_right": "dolly_pull_out"}
SHOT_SIZES = ["ECU", "CU", "MCU", "MS", "MLS", "WS", "EWS"]
BEATS = ["hook", "context", "twist_setup", "escalation", "climax_reversal", "payoff", "resolution"]
PHASE_DUR = {"hook": (1.8, 2.5), "context": (2.6, 3.4), "twist_setup": (2.2, 3.0), "escalation": (1.4, 2.0),
             "climax_reversal": (0.9, 1.6), "payoff": (2.0, 3.0), "resolution": (2.8, 3.5)}
SFX_NAMES = ["whoosh_transition", "bass_impact_twist", "coin_clink", "knock_or_tap", "tension_riser", "thunder_or_storm", "triumph_chime"]
PROP_NAMES = ["pillars", "coins", "rain", "lantern", "dust", "beams", "waves", "godrays"]

THREE_VERSION = "0.186.0"


# ----------------------------------------------------------------------------------------------
# Utilities
# ----------------------------------------------------------------------------------------------
class PipelineError(RuntimeError):
    pass


class RenderError(PipelineError):
    pass


def sh(cmd: list[str], *, inp: Optional[bytes] = None, cwd: Optional[str] = None, timeout: int = 900,
       check: bool = True) -> subprocess.CompletedProcess:
    r = subprocess.run(cmd, input=inp, cwd=cwd, capture_output=True, timeout=timeout)
    if check and r.returncode != 0:
        raise PipelineError(f"command failed ({r.returncode}): {' '.join(cmd[:6])} ... :: {r.stderr.decode(errors='replace')[-600:]}")
    return r


def ffprobe(path: Path) -> dict:
    r = sh(["ffprobe", "-v", "error", "-show_streams", "-show_format", "-of", "json", str(path)])
    return json.loads(r.stdout)


def media_duration(path: Path) -> float:
    return float(ffprobe(path)["format"]["duration"])


def backoff(attempt: int, base: float = 1.5) -> None:
    time.sleep(min(60.0, base * (2 ** attempt)) + secrets.SystemRandom().random())


def extract_json(text: str) -> Any:
    t = text.strip()
    t = re.sub(r"^```(?:json)?\s*", "", t)
    t = re.sub(r"\s*```$", "", t)
    try:
        return json.loads(t)
    except json.JSONDecodeError:
        pass
    m = re.search(r"[\{\[]", t)
    if not m:
        raise ValueError("no JSON found in model output")
    start = m.start()
    end = max(t.rfind("}"), t.rfind("]"))
    return json.loads(t[start:end + 1])


def slugify(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")[:48] or "story"


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def sec_to_ass(t: float) -> str:
    t = max(0.0, t)
    cs = int(round(t * 100))
    return f"{cs // 360000}:{(cs // 6000) % 60:02d}:{(cs // 100) % 60:02d}.{cs % 100:02d}"


# ----------------------------------------------------------------------------------------------
# Config
# ----------------------------------------------------------------------------------------------
@dataclass
class Config:
    cf_account: str
    cf_token: str
    gemini_key: str
    gh_token: str
    repo: str
    output_dir: Path
    count: int
    skip_qa: bool
    custom_topics: list[str]
    gemini_models: list[str]
    render_w: int
    render_h: int

    @staticmethod
    def load(args: argparse.Namespace) -> "Config":
        missing = [k for k in ("CLOUDFLARE_ACCOUNT_ID", "CLOUDFLARE_API_TOKEN", "GEMINI_API_KEY") if not os.environ.get(k)]
        if missing:
            raise PipelineError("Missing required secrets/env vars: " + ", ".join(missing) +
                                ". Add them under Repo Settings > Secrets and variables > Actions.")
        chain = os.environ.get("GEMINI_MODELS") or os.environ.get("GEMINI_MODEL") or \
            "gemini-4-carbon,gemini-4-neon,gemini-4-hydrogen,gemini-3.8-flash,gemini-2.5-flash"
        models = [m.strip() for m in chain.split(",") if m.strip()]
        if "gemini-2.5-flash" not in models:
            models.append("gemini-2.5-flash")
        return Config(
            cf_account=os.environ["CLOUDFLARE_ACCOUNT_ID"], cf_token=os.environ["CLOUDFLARE_API_TOKEN"],
            gemini_key=os.environ["GEMINI_API_KEY"], gh_token=os.environ.get("GITHUB_TOKEN", ""),
            repo=os.environ.get("GITHUB_REPOSITORY", ""), output_dir=Path(args.output_dir).resolve(), count=args.count,
            skip_qa=args.skip_qa, custom_topics=[os.environ.get("CUSTOM_TOPIC_1", ""), os.environ.get("CUSTOM_TOPIC_2", "")],
            gemini_models=models, render_w=int(os.environ.get("RENDER_W", "720")), render_h=int(os.environ.get("RENDER_H", "1280")))


# ----------------------------------------------------------------------------------------------
# Pydantic schemas (validated structured output)
# ----------------------------------------------------------------------------------------------
class _M(BaseModel):
    model_config = ConfigDict(extra="ignore")


class Candidate(_M):
    title: str
    premise: str
    figures: list[str] = Field(default_factory=list)
    era: str = ""
    region: str = ""
    verified_basis: str = ""
    score: float = 0


class CandidateList(_M):
    candidates: list[Candidate]


class Line(_M):
    speaker: str = "NARRATOR"
    text: str
    emotion: str = "neutral"
    pause_before: str = "none"  # none | twist | held


class Character(_M):
    id: str
    name: str = ""
    speaker: str = "NARRATOR"
    anchor: str = ""


class ScriptPackage(_M):
    title: str
    pillar: str = "A"
    color_palette_id: int = 1
    bpm: int = 100
    story_time: str = ""
    context_note: str = ""
    figures: list[str] = Field(default_factory=list)
    era: str = ""
    region: str = ""
    triumphant_ending: bool = False
    characters: list[Character] = Field(default_factory=list)
    lines: list[Line]
    emphasis_words: list[str] = Field(default_factory=list)


class MoveSpec(_M):
    name: str = "static_hold"
    start_frame_pose: Any = ""
    end_frame_pose: Any = ""
    speed_curve: str = "smooth"
    holds: Any = ""
    trigger: Any = ""


class Shot(_M):
    id: int = 0
    start_sec: float = 0
    end_sec: float = 2
    beat: str = "context"
    subject_and_action: Any = ""
    shot_size: str = "MS"
    scale_reference: Any = None
    angle_and_height: str = "eye_level"
    lens_and_focus: Any = Field(default_factory=dict)
    camera_move: MoveSpec = Field(default_factory=MoveSpec)
    screen_direction: str = "L_TO_R"
    sound_cut_cue: Any = ""
    sfx: list[Any] = Field(default_factory=list)
    plate_id: Any = ""
    subject_plate_id: Any = ""
    props: list[str] = Field(default_factory=list)
    mood: str = "warm"
    callout: Any = ""
    crowd: int = 0
    impact: bool = False
    held: bool = False


class Plate(_M):
    id: str
    kind: str = "background"
    prompt: str = ""
    character_id: str = ""


class Plan(_M):
    plates: list[Plate]
    shots: list[Shot]


class SeoPackage(_M):
    title: str
    ab_titles: list[str] = Field(default_factory=list)
    description_hook: str = ""
    source_note: str = ""
    cta_question: str = ""
    hashtags: list[str] = Field(default_factory=list)
    tags: list[str] = Field(default_factory=list)
    pinned_comment: str = ""


class AuditResult(_M):
    score: int = 0
    frame0_ok: bool = True
    hook_matches: bool = True
    captions_ok: bool = True
    audio_ok: bool = True
    style_ok: bool = True
    findings: list[str] = Field(default_factory=list)
    repair_directives: list[str] = Field(default_factory=list)


# ----------------------------------------------------------------------------------------------
# Google AI Studio (Gemini)
# ----------------------------------------------------------------------------------------------
class GoogleAIStudioClient:
    def __init__(self, cfg: Config):
        self.key = cfg.gemini_key
        self.models = list(cfg.gemini_models)
        self.dead: set[str] = set()
        self.hdr = {"x-goog-api-key": self.key, "Content-Type": "application/json"}

    def generate(self, parts: list[dict], *, temperature: float = 1.0, top_p: float = 0.95, json_mode: bool = True,
                 system: str = "", max_tokens: int = 65000) -> str:
        last_err = ""
        for model in [m for m in self.models if m not in self.dead] or self.models:
            for use_thinking in (True, False):
                gen_cfg: dict[str, Any] = {"temperature": temperature, "topP": top_p, "maxOutputTokens": max_tokens}
                if json_mode:
                    gen_cfg["responseMimeType"] = "application/json"
                if use_thinking:
                    gen_cfg["thinkingConfig"] = {"thinkingBudget": 24576}  # high-effort reasoning
                body: dict[str, Any] = {"contents": [{"role": "user", "parts": parts}], "generationConfig": gen_cfg}
                if system:
                    body["systemInstruction"] = {"parts": [{"text": system}]}
                url = f"{GEMINI_BASE}/v1beta/models/{model}:generateContent"
                for attempt in range(4):
                    try:
                        r = requests.post(url, headers=self.hdr, json=body, timeout=300)
                    except requests.RequestException as e:
                        last_err = f"{model}: network {type(e).__name__}"
                        backoff(attempt)
                        continue
                    if r.status_code in (429, 500, 502, 503, 504):
                        last_err = f"{model}: HTTP {r.status_code}"
                        log.warning("Gemini %s -> HTTP %s, retry %d", model, r.status_code, attempt + 1)
                        backoff(attempt, 3)
                        continue
                    if r.status_code in (400, 404):
                        txt = r.text[:300]
                        last_err = f"{model}: HTTP {r.status_code} {txt}"
                        if "thinking" in txt.lower() and use_thinking:
                            break  # retry without thinkingConfig
                        if r.status_code == 404 or "not found" in txt.lower() or "not supported" in txt.lower():
                            log.warning("Gemini model %s unavailable (%s) -> next in chain", model, r.status_code)
                            self.dead.add(model)
                            break
                        raise PipelineError(f"Gemini rejected request: {txt}")
                    if r.status_code in (401, 403):
                        raise PipelineError(f"Gemini auth failed (HTTP {r.status_code}). Check GEMINI_API_KEY.")
                    if r.status_code != 200:
                        last_err = f"{model}: HTTP {r.status_code}"
                        backoff(attempt)
                        continue
                    try:
                        cand = r.json()["candidates"][0]
                        text = "".join(p.get("text", "") for p in cand["content"]["parts"] if not p.get("thought"))
                    except (KeyError, IndexError, ValueError):
                        last_err = f"{model}: empty/blocked response"
                        backoff(attempt)
                        continue
                    if text.strip():
                        if model != self.models[0]:
                            log.info("Gemini answered via fallback model %s", model)
                        return text
                    last_err = f"{model}: empty text"
                else:
                    continue
                if model in self.dead:
                    break
                if use_thinking and "thinking" in last_err.lower():
                    continue
                break
        raise PipelineError(f"All Gemini models failed. Last error: {last_err}")

    def generate_json(self, prompt: str, model_cls: type[BaseModel], *, system: str = "", parts_extra: Optional[list] = None,
                      temperature: float = 1.0) -> Any:
        parts = (parts_extra or []) + [{"text": prompt}]
        err = ""
        for attempt in range(2):
            p = parts if attempt == 0 else parts + [{"text": f"\nYour previous output failed validation: {err}\nReturn ONLY corrected valid JSON."}]
            text = self.generate(p, system=system, temperature=temperature)
            try:
                return model_cls.model_validate(extract_json(text))
            except Exception as e:  # noqa: BLE001
                err = str(e)[:500]
                log.warning("Gemini JSON validation failed (%s): %s", model_cls.__name__, err[:200])
        raise PipelineError(f"Gemini could not produce valid {model_cls.__name__}: {err}")

    # ---- Files API (watch skill) ----
    def upload_video(self, path: Path) -> dict:
        size = path.stat().st_size
        h = {"x-goog-api-key": self.key, "X-Goog-Upload-Protocol": "resumable", "X-Goog-Upload-Command": "start",
             "X-Goog-Upload-Header-Content-Length": str(size), "X-Goog-Upload-Header-Content-Type": "video/mp4",
             "Content-Type": "application/json"}
        r = requests.post(f"{GEMINI_BASE}/upload/v1beta/files", headers=h, json={"file": {"display_name": path.name}}, timeout=60)
        r.raise_for_status()
        up_url = r.headers["x-goog-upload-url"]
        h2 = {"Content-Length": str(size), "X-Goog-Upload-Offset": "0", "X-Goog-Upload-Command": "upload, finalize"}
        r = requests.post(up_url, headers=h2, data=path.read_bytes(), timeout=600)
        r.raise_for_status()
        f = r.json()["file"]
        deadline = time.time() + 300
        n = 0
        while f.get("state") != "ACTIVE":
            if f.get("state") == "FAILED" or time.time() > deadline:
                raise PipelineError(f"Gemini file processing {f.get('state')} / timeout")
            time.sleep(min(15, 2 * (1.5 ** n)))
            n += 1
            f = requests.get(f"{GEMINI_BASE}/v1beta/{f['name']}", headers={"x-goog-api-key": self.key}, timeout=60).json()
        return f

    def delete_file(self, name: str) -> None:
        try:
            requests.delete(f"{GEMINI_BASE}/v1beta/{name}", headers={"x-goog-api-key": self.key}, timeout=30)
        except requests.RequestException as e:
            log.warning("Could not delete Gemini file %s: %s", name, type(e).__name__)

    def tts_pcm(self, text: str, speaker: str) -> bytes:
        voice = GEMINI_TTS_VOICE.get(speaker, "Charon")
        body = {"contents": [{"parts": [{"text": text}]}],
                "generationConfig": {"responseModalities": ["AUDIO"], "speechConfig": {"voiceConfig": {"prebuiltVoiceConfig": {"voiceName": voice}}}}}
        for model in ("gemini-3.8-flash-tts", "gemini-2.5-flash-preview-tts"):
            r = requests.post(f"{GEMINI_BASE}/v1beta/models/{model}:generateContent", headers=self.hdr, json=body, timeout=120)
            if r.status_code == 200:
                try:
                    return base64.b64decode(r.json()["candidates"][0]["content"]["parts"][0]["inlineData"]["data"])
                except (KeyError, IndexError, ValueError):
                    continue
        raise PipelineError("Gemini TTS unavailable")


# ----------------------------------------------------------------------------------------------
# Cloudflare Workers AI
# ----------------------------------------------------------------------------------------------
class CFError(PipelineError):
    pass


class CloudflareWorkersAIClient:
    def __init__(self, cfg: Config):
        self.base = f"https://api.cloudflare.com/client/v4/accounts/{cfg.cf_account}/ai/run/"
        self.auth = {"Authorization": f"Bearer {cfg.cf_token}"}

    def run(self, model: str, *, body: Optional[dict] = None, data: Optional[bytes] = None, ctype: str = "application/octet-stream",
            timeout: int = 240) -> requests.Response:
        last = ""
        for attempt in range(5):  # 1 try + max 4 retries
            try:
                if body is not None:
                    r = requests.post(self.base + model, headers={**self.auth, "Content-Type": "application/json"}, json=body, timeout=timeout)
                else:
                    r = requests.post(self.base + model, headers={**self.auth, "Content-Type": ctype}, data=data, timeout=timeout)
            except requests.RequestException as e:
                last = type(e).__name__
                backoff(attempt)
                continue
            if r.status_code in (429, 500, 502, 503, 504):
                last = f"HTTP {r.status_code}"
                log.warning("Cloudflare %s -> %s, retry %d", model, last, attempt + 1)
                backoff(attempt, 2)
                continue
            if r.status_code >= 400:
                raise CFError(f"{model} HTTP {r.status_code}: {r.text[:300]}")
            return r
        raise CFError(f"{model} failed after retries: {last}")

    def image(self, prompt: str, seed: int) -> bytes:
        models = [m for m in [os.environ.get("CF_IMAGE_MODEL"), "@cf/black-forest-labs/flux-1-schnell",
                              "@cf/stabilityai/stable-diffusion-xl-base-1.0"] if m]
        last: Exception = CFError("no image model")
        for model in models:
            variants: list[dict] = []
            if "flux" in model:
                variants = [{"prompt": prompt, "steps": 6, "seed": seed, "width": 768, "height": 1344},
                            {"prompt": prompt, "steps": 6, "seed": seed}]
            else:
                variants = [{"prompt": prompt, "width": 768, "height": 1344, "seed": seed}, {"prompt": prompt}]
            for payload in variants:
                try:
                    r = self.run(model, body=payload)
                    if "json" in r.headers.get("content-type", ""):
                        return base64.b64decode(r.json()["result"]["image"])
                    if len(r.content) > 1000:
                        return r.content
                except (CFError, KeyError, ValueError) as e:
                    last = e
                    if isinstance(e, CFError) and "HTTP 4" not in str(e):
                        break
        raise CFError(f"all image models failed: {last}")

    def tts_mp3(self, text: str, speaker: str) -> bytes:
        r = self.run("@cf/deepgram/aura-2-en", body={"text": text, "speaker": VOICE_MAP.get(speaker, "orion"), "encoding": "mp3"})
        if "json" in r.headers.get("content-type", ""):
            j = r.json()
            audio = j.get("result", {}).get("audio") or j.get("audio")
            if not audio:
                raise CFError("Aura-2 JSON without audio")
            return base64.b64decode(audio)
        if len(r.content) < 500:
            raise CFError("Aura-2 returned empty audio")
        return r.content

    def transcribe_words(self, wav_bytes: bytes) -> list[dict]:
        try:
            r = self.run("@cf/deepgram/nova-3", data=wav_bytes, ctype="audio/wav", timeout=300)
        except CFError:
            r = self.run("@cf/deepgram/nova-3", body={"audio": {"body": base64.b64encode(wav_bytes).decode(), "contentType": "audio/wav"}}, timeout=300)
        j = r.json()
        res = j.get("result", j)
        words = res["results"]["channels"][0]["alternatives"][0]["words"]
        return [{"w": x.get("punctuated_word") or x["word"], "start": float(x["start"]), "end": float(x["end"])} for x in words]

    def llama_json(self, prompt: str) -> Any:
        r = self.run("@cf/meta/llama-3.3-70b-instruct-fp8-fast",
                     body={"messages": [{"role": "user", "content": prompt}], "max_tokens": 4096, "response_format": {"type": "json_object"}})
        res = r.json().get("result", {})
        out = res.get("response")
        return out if isinstance(out, (dict, list)) else extract_json(out or "{}")


# ----------------------------------------------------------------------------------------------
# GitHub release history (zero-repeat dedup without a third file)
# ----------------------------------------------------------------------------------------------
class GitHubHistoryClient:
    def __init__(self, cfg: Config):
        self.cfg = cfg

    def fetch_previous_release_topics(self) -> dict:
        out = {"titles": [], "figures": set(), "premises": []}
        if not (self.cfg.repo and self.cfg.gh_token):
            log.info("GitHub history unavailable (no repo/token); dedup limited to blocklists.")
            return out
        try:
            r = requests.get(f"https://api.github.com/repos/{self.cfg.repo}/releases?per_page=100",
                             headers={"Authorization": f"Bearer {self.cfg.gh_token}", "Accept": "application/vnd.github+json"}, timeout=30)
            r.raise_for_status()
            for rel in r.json():
                body = (rel.get("body") or "")
                for m in re.finditer(r"^TITLE:\s*(.+)$", body, re.M):
                    out["titles"].append(m.group(1).strip())
                for m in re.finditer(r"^FIGURES:\s*(.+)$", body, re.M):
                    out["figures"].update(x.strip().lower() for x in m.group(1).split(";") if x.strip())
                for m in re.finditer(r"^PREMISE:\s*(.+)$", body, re.M):
                    out["premises"].append(m.group(1).strip())
            log.info("History: %d prior titles, %d figures", len(out["titles"]), len(out["figures"]))
        except Exception as e:  # noqa: BLE001
            log.warning("Could not read release history (%s); continuing with blocklists only.", type(e).__name__)
        return out


# ----------------------------------------------------------------------------------------------
# Zelva niche engine: random topics, 7-beat script
# ----------------------------------------------------------------------------------------------
STORY_RULES = """You write scripts for a premium retro-animated history Shorts channel in the exact vein of Zelva.
STRUCTURE (present tense, cinematic narration, calm measured weight, never hype):
 beat1 hook (0-4s): drop straight into physical danger / mystery / moral shock. Never "Did you know", never "Welcome", never "In today's video".
 beat2 stakes & context. beat3 inciting twist / crazy plan. beat4 rhythmic montage / countdown with explicit markers ("Day six", "Two down, four to go").
 beat5 climax then a held silence then reversal. beat6 one unforgettable philosophical or ironic line. beat7 quiet poetic resolution / loopable image.
 Ending is quiet and leaves residue: NO subscribe request, no stinger, no cheer. No internet slang, no meme tone.
 Total 175-235 spoken words (including dialogue). 2 to 4 short in-character dialogue lines (3-12 words), speakers from:
 NARRATOR, VILLAIN_DEEP, ELDER_WISE, CHILD_OR_YOUTH, HERO_GRITTY, WOMAN_WARM.
 Split narration into short sentence-sized lines. Use pause_before: "none" normally, "twist" (before a reveal), "held" (single silent beat before the final reversal).
 Stories must be TRUE (or authentic named regional folklore). Never invent facts about real people."""


class ZelvaNicheEngine:
    def __init__(self, gem: GoogleAIStudioClient, cf: CloudflareWorkersAIClient, history: dict):
        self.gem, self.cf, self.history = gem, cf, history
        self.rng = secrets.SystemRandom()

    def roll_random_topic_seeds(self, n: int = 2) -> list[dict]:
        pillars = self.rng.sample(list(PILLARS), n)
        eras = self.rng.sample(ERAS, n)
        regions = self.rng.sample(REGIONS, n)
        twists = self.rng.sample(TWISTS, n)
        roles = self.rng.sample(ROLES, n)
        return [{"pillar": pillars[i], "pillar_name": PILLARS[pillars[i]], "era": eras[i], "region": regions[i],
                 "twist": twists[i], "role": roles[i], "nonce": secrets.token_hex(8)} for i in range(n)]

    def _blocked(self, c: Candidate, extra_titles: list[str]) -> bool:
        text = " ".join([c.title, c.premise, " ".join(c.figures)]).lower()
        for tup in ZELVA_ORIGINAL_BLOCKLIST:
            if all(k in text for k in tup):
                return True
        if any(k in text for k in OVERUSED_CLICHE_BLOCKLIST):
            return True
        if any(f.lower() in self.history["figures"] for f in c.figures):
            return True
        for t in self.history["titles"] + extra_titles:
            if difflib.SequenceMatcher(None, c.title.lower(), t.lower()).ratio() >= 0.55:
                return True
        for p in self.history["premises"]:
            if difflib.SequenceMatcher(None, c.premise.lower()[:160], p.lower()[:160]).ratio() >= 0.7:
                return True
        return False

    def pick_topic(self, seed: dict, taken_titles: list[str], custom: str = "") -> Candidate:
        if custom.strip():
            return Candidate(title=custom.strip()[:80], premise=custom.strip(), figures=[], era=seed["era"], region=seed["region"], score=100)
        excl = [f"{', '.join(self.history['figures'])}" if self.history["figures"] else "", "; ".join(self.history["titles"][-60:])]
        prompt = f"""{STORY_RULES}

TASK: Propose EXACTLY 8 distinct, obscure, verified-fact (or authentic regional folklore) candidate stories matching this random creative tuple.
Nonce (entropy, ignore semantically): {seed['nonce']}
pillar: {seed['pillar']} = {seed['pillar_name']}
historical_era: {seed['era']}
geo_region: {seed['region']}
twist_archetype: {seed['twist']}
protagonist_role: {seed['role']}

FORBIDDEN (existing channel videos, never remake or paraphrase): Sultan and starving hunting dogs; Emperor Michael III & Basil the Macedonian; Isaac Newton & South Sea Bubble; Balmis 22 orphans smallpox expedition; Frank "Pistol Pete" Eaton / Oklahoma State; 1907 Bonnie Vale mine rescue / Herbert Hoover.
FORBIDDEN CLICHES: {', '.join(OVERUSED_CLICHE_BLOCKLIST)}.
Already covered (never repeat): {excl[0]} | {excl[1]} | {'; '.join(taken_titles)}

Score each on (a) 0-3s visual shock hook, (b) mid-story escalation twist, (c) emotional/philosophical gut-punch, (d) suitability for 2.5D cel-shaded staging; give total 0-100 in "score".
Return JSON: {{"candidates":[{{"title":"working title","premise":"2 sentences incl. the twist","figures":["named people/places"],"era":"","region":"","verified_basis":"how it is documented","score":0}}]}}"""
        try:
            res: CandidateList = self.gem.generate_json(prompt, CandidateList, temperature=1.0)
        except PipelineError as e:
            log.warning("Gemini topic ideation failed (%s); trying Cloudflare Llama backup", e)
            res = CandidateList.model_validate(self.cf.llama_json(prompt))
        ok = [c for c in res.candidates if not self._blocked(c, taken_titles)]
        qualified = [c for c in ok if c.score >= 85]
        pool = qualified or sorted(ok, key=lambda c: -c.score)[:3]
        if not pool:
            raise PipelineError("No unblocked topic candidates produced.")
        pick = secrets.SystemRandom().choice(pool)
        log.info("Topic picked: %s (score %s) from %d qualified / %d unblocked", pick.title, pick.score, len(qualified), len(ok))
        return pick

    def write_script(self, cand: Candidate, seed: dict) -> ScriptPackage:
        palette_help = "; ".join(f"{k}={v['name']}" for k, v in PALETTES.items())
        prompt = f"""{STORY_RULES}

Write the full script for this story.
Title idea: {cand.title}
Premise: {cand.premise}
Figures: {', '.join(cand.figures)}   Era: {cand.era or seed['era']}   Region: {cand.region or seed['region']}
Pillar: {seed['pillar']} ({seed['pillar_name']})

Also output:
- title: curiosity-gap title, 5-9 words, under 55 chars, WITHOUT emoji.
- color_palette_id: pick 1-4 by mood ({palette_help}); bpm 92-118; story_time (span of events in-world); context_note (1 sentence grounding the real history/folklore origin).
- characters: every recurring character with id, name, speaker tag, and "anchor": exact clothing colors, hair silhouette, face geometry, hat/beard/props (used verbatim for every image so they never morph).
- emphasis_words: 6-12 single dramatic words from the narration.
- triumphant_ending: true if heroic major-key resolution fits, false for haunting minor.
JSON: {{"title":"","pillar":"{seed['pillar']}","color_palette_id":1,"bpm":100,"story_time":"","context_note":"","figures":[],"era":"","region":"","triumphant_ending":false,"characters":[{{"id":"c1","name":"","speaker":"HERO_GRITTY","anchor":""}}],"lines":[{{"speaker":"NARRATOR","text":"","emotion":"tense","pause_before":"none"}}],"emphasis_words":[]}}"""
        feedback = ""
        best: Optional[ScriptPackage] = None
        for attempt in range(2):
            sp: ScriptPackage = self.gem.generate_json(prompt + feedback, ScriptPackage, temperature=0.9)
            words = sum(len(l.text.split()) for l in sp.lines)
            dial = sum(1 for l in sp.lines if l.speaker != "NARRATOR")
            best = sp
            if 175 <= words <= 235 and 2 <= dial <= 4 and sum(1 for l in sp.lines if l.pause_before == "held") >= 1:
                break
            feedback = f"\nREVISION NEEDED: previous had {words} words, {dial} dialogue lines. Must be 175-235 words, 2-4 dialogue lines, one pause_before 'held'."
            log.warning("Script off-spec (%d words, %d dialogue); regenerating once", words, dial)
        assert best is not None
        for l in best.lines:
            if l.speaker not in VOICE_MAP:
                l.speaker = "NARRATOR"
            if l.pause_before not in ("none", "twist", "held"):
                l.pause_before = "none"
        best.color_palette_id = best.color_palette_id if best.color_palette_id in PALETTES else 1
        best.bpm = max(88, min(120, best.bpm))
        if not best.figures:
            best.figures = cand.figures
        best.era, best.region = best.era or cand.era, best.region or cand.region
        return best


# ----------------------------------------------------------------------------------------------
# Audio: TTS, timeline, procedural BGM/SFX, mastering
# ----------------------------------------------------------------------------------------------
def decode_audio(data: bytes, fmt: Optional[str] = None, pitch_up: bool = False) -> np.ndarray:
    cmd = ["ffmpeg", "-v", "error"]
    if fmt == "s16le24k":
        cmd += ["-f", "s16le", "-ar", "24000", "-ac", "1"]
    cmd += ["-i", "pipe:0", "-ac", "1", "-ar", str(SR)]
    if pitch_up:  # +1.5 semitones: asetrate then compensate tempo
        cmd += ["-af", f"asetrate={int(SR * 1.0905)},atempo=0.917,aresample={SR}"]
    cmd += ["-f", "f32le", "pipe:1"]
    r = sh(cmd, inp=data)
    arr = np.frombuffer(r.stdout, dtype=np.float32).copy()
    if arr.size < SR * 0.05:
        raise PipelineError("decoded audio too short")
    return arr


def wav_bytes(arr: np.ndarray, sr: int = SR) -> bytes:
    buf = io.BytesIO()
    with wave.open(buf, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(sr)
        w.writeframes((np.clip(arr, -1, 1) * 32767).astype(np.int16).tobytes())
    return buf.getvalue()


def _rms(a: np.ndarray) -> float:
    return float(np.sqrt(np.mean(a ** 2)) + 1e-9)


@dataclass
class Timeline:
    voice: np.ndarray
    spans: list[dict]          # per line: start, end, speaker, text
    words: list[dict]          # word-level timestamps
    duration: float            # end of speech
    env: list[float]           # 30fps amplitude envelope


class AudioAndMasteringEngine:
    def __init__(self, cf: CloudflareWorkersAIClient, gem: GoogleAIStudioClient):
        self.cf, self.gem = cf, gem

    # ---- TTS cascade: Cloudflare Aura-2 -> Gemini TTS -> edge-tts ----
    def speak(self, text: str, speaker: str) -> np.ndarray:
        pitch = speaker == "CHILD_OR_YOUTH"
        try:
            return decode_audio(self.cf.tts_mp3(text, speaker), pitch_up=pitch)
        except Exception as e:  # noqa: BLE001
            log.warning("Aura-2 failed for %s (%s) -> Gemini TTS", speaker, str(e)[:120])
        try:
            return decode_audio(self.gem.tts_pcm(text, speaker), fmt="s16le24k", pitch_up=False)
        except Exception as e:  # noqa: BLE001
            log.warning("Gemini TTS failed (%s) -> edge-tts", str(e)[:120])
        import edge_tts  # noqa: PLC0415
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "e.mp3"
            asyncio.run(edge_tts.Communicate(text, EDGE_VOICE.get(speaker, EDGE_VOICE["NARRATOR"])).save(str(p)))
            return decode_audio(p.read_bytes(), pitch_up=pitch)

    def build_timeline(self, script: ScriptPackage) -> Timeline:
        segs: list[np.ndarray] = []
        spans: list[dict] = []
        t = 0.0
        prev_speaker = None
        for i, line in enumerate(script.lines):
            a = self.speak(line.text, line.speaker)
            a = a * (0.11 / _rms(a))  # per-line level match
            a = np.clip(a, -0.98, 0.98)
            if i == 0:
                gap = 0.0
            elif line.pause_before == "held":
                gap = 1.15
            elif line.pause_before == "twist":
                gap = 0.55
            elif line.speaker != "NARRATOR" or prev_speaker != "NARRATOR":
                gap = 0.20
            else:
                gap = 0.15
            if gap:
                segs.append(np.zeros(int(gap * SR), dtype=np.float32))
                t += gap
            spans.append({"start": t, "end": t + len(a) / SR, "speaker": line.speaker, "text": line.text,
                          "pause": line.pause_before, "emotion": line.emotion})
            segs.append(a.astype(np.float32))
            t += len(a) / SR
            prev_speaker = line.speaker
        voice = np.concatenate(segs)
        dur = len(voice) / SR
        words = self.align_words(voice, spans)
        n = int(math.ceil((dur + 1.4) * FPS))
        win = SR // FPS
        env = [float(np.sqrt(np.mean(voice[i * win:(i + 1) * win] ** 2))) if i * win < len(voice) else 0.0 for i in range(n)]
        mx = max(env) or 1.0
        env = [min(1.0, e / mx * 1.4) for e in env]
        return Timeline(voice, spans, words, dur, env)

    def align_words(self, voice: np.ndarray, spans: list[dict]) -> list[dict]:
        expected = sum(len(s["text"].split()) for s in spans)
        try:
            words = self.cf.transcribe_words(wav_bytes(voice))
            if abs(len(words) - expected) <= max(6, expected * 0.12):
                log.info("Nova-3 aligned %d words (script %d)", len(words), expected)
                return words
            log.warning("Nova-3 word count %d far from script %d; using proportional alignment", len(words), expected)
        except Exception as e:  # noqa: BLE001
            log.warning("Nova-3 alignment failed (%s); using proportional alignment", str(e)[:120])
        out = []
        for s in spans:
            ws = s["text"].split()
            wt = [max(1, len(re.findall(r"[aeiouy]+", w.lower()))) + 0.3 * len(w) / 5 for w in ws]
            tot = sum(wt)
            cur = s["start"]
            for w, x in zip(ws, wt):
                d = (s["end"] - s["start"]) * x / tot
                out.append({"w": w, "start": cur, "end": cur + d})
                cur += d
        return out

    # ---- procedural SFX ----
    @staticmethod
    def _env(n: int, a: float, d: float) -> np.ndarray:
        t = np.arange(n) / SR
        return np.minimum(1, t / max(a, 1e-4)) * np.exp(-t / d)

    def sfx(self, name: str) -> np.ndarray:
        rng = np.random.default_rng(zlib.crc32(name.encode()))
        from scipy.signal import butter, lfilter  # noqa: PLC0415
        if name == "whoosh_transition":
            n = int(0.28 * SR)
            noise = rng.standard_normal(n)
            t = np.linspace(0, 1, n)
            out = np.zeros(n)
            for lo, hi in ((300, 4000),):
                b, a = butter(2, [lo / (SR / 2), min(0.99, (hi * (0.3 + t.mean())) / (SR / 2))], btype="band")
                out = lfilter(b, a, noise)
            return out * np.sin(np.pi * t) ** 1.5 * 0.5
        if name == "bass_impact_twist":
            n = int(0.65 * SR)
            t = np.arange(n) / SR
            f = 38 + (110 - 38) * np.exp(-t * 9)
            boom = np.sin(2 * np.pi * np.cumsum(f) / SR) * np.exp(-t / 0.28)
            click = rng.standard_normal(n) * np.exp(-t / 0.012) * 0.4
            return (boom + click) * 0.9
        if name == "coin_clink":
            n = int(0.9 * SR)
            out = np.zeros(n)
            for k in range(5):
                off = int(k * 0.07 * SR + rng.random() * 0.02 * SR)
                m = n - off
                t = np.arange(m) / SR
                fr = rng.uniform(2800, 6200)
                s = np.sin(2 * np.pi * fr * t + 2.5 * np.sin(2 * np.pi * fr * 1.41 * t)) * np.exp(-t / 0.09)
                out[off:] += s * 0.25
            return out
        if name == "knock_or_tap":
            n = int(0.25 * SR)
            t = np.arange(n) / SR
            return (np.sin(2 * np.pi * 180 * t) * np.exp(-t / 0.035) + 0.5 * np.sin(2 * np.pi * 420 * t) * np.exp(-t / 0.02)) * 0.8
        if name == "tension_riser":
            n = int(2.0 * SR)
            t = np.arange(n) / SR
            f = 200 + 1400 * (t / 2) ** 2
            tone = np.sin(2 * np.pi * np.cumsum(f) / SR) + 0.5 * np.sin(2 * np.pi * np.cumsum(f * 2) / SR)
            noise = rng.standard_normal(n) * 0.3
            return (tone * 0.3 + noise * (t / 2)) * (t / 2) ** 1.4 * 0.6
        if name == "thunder_or_storm":
            n = int(2.2 * SR)
            t = np.arange(n) / SR
            b, a = butter(2, 160 / (SR / 2), btype="low")
            rum = lfilter(b, a, rng.standard_normal(n)) * 6 * np.exp(-t / 0.9)
            crack = rng.standard_normal(n) * np.exp(-t / 0.02) * 0.6
            return (rum + crack) * 0.7
        if name == "triumph_chime":
            n = int(2.4 * SR)
            t = np.arange(n) / SR
            out = sum(np.sin(2 * np.pi * f * t) * np.exp(-t / 1.1) * w for f, w in ((523.25, 1), (659.25, 0.8), (783.99, 0.7), (1046.5, 0.5)))
            return out * 0.18
        return np.zeros(int(0.1 * SR))

    def build_sfx_track(self, shots: list[Shot], total: float) -> tuple[np.ndarray, list[dict]]:
        track = np.zeros(int(total * SR))
        placed = []
        for s in shots:
            events = list(s.sfx)
            if not events and s.camera_move.name == "whip_pan_transition":
                events = [{"name": "whoosh_transition", "at_offset": -0.1}]
            if not events and s.impact:
                events = [{"name": "bass_impact_twist", "at_offset": 0.0}]
            for ev in events:
                name = ev.get("name", "")
                if name not in SFX_NAMES:
                    continue
                at = max(0.0, s.start_sec + float(ev.get("at_offset", 0.0)))
                snd = self.sfx(name)
                i0 = int(at * SR)
                seg = snd[: max(0, len(track) - i0)]
                track[i0:i0 + len(seg)] += seg
                placed.append({"name": name, "t": at, "shot": s.id})
        return np.clip(track, -1, 1), placed

    # ---- procedural cinematic BGM ----
    def build_bgm(self, dur: float, bpm: int, tension: list[tuple[float, float]], triumphant: bool) -> np.ndarray:
        from scipy.signal import butter, lfilter  # noqa: PLC0415
        n = int(dur * SR)
        t = np.arange(n) / SR
        bar = 240.0 / bpm
        beat = 60.0 / bpm
        roots = [110.0, 87.31, 130.81, 98.0]
        pad = np.zeros(n)
        nbars = int(dur / bar) + 1
        for i in range(nbars):
            r = roots[i % 4]
            last_third = (i * bar) > dur * 0.78
            third = 1.2599 if (triumphant and last_third) else 1.1892
            i0, i1 = int(i * bar * SR), min(n, int((i + 1) * bar * SR + 0.4 * SR))
            if i0 >= n:
                break
            tt = t[i0:i1]
            seg = np.zeros(len(tt))
            for ratio in (1.0, third, 1.4983, 2.0):
                for det in (-0.004, 0.0, 0.004):
                    ph = (tt * r * ratio * (1 + det)) % 1.0
                    seg += (2 * np.abs(2 * ph - 1) - 1) * 0.15  # triangle (cello-ish)
            seg += np.sin(2 * np.pi * (r / 2) * tt) * 0.5  # sub drone
            fade = np.minimum(1, np.arange(len(tt)) / (0.25 * SR)) * np.minimum(1, (len(tt) - np.arange(len(tt))) / (0.4 * SR))
            pad[i0:i1] += seg * fade
        b, a = butter(2, 1100 / (SR / 2), btype="low")
        pad = lfilter(b, a, pad)
        perc = np.zeros(n)
        k = 0
        while k * beat < dur:
            i0 = int(k * beat * SR)
            m = min(n - i0, int(0.35 * SR))
            if m > 0:
                tt = np.arange(m) / SR
                f = 42 + 50 * np.exp(-tt * 28)
                kick = np.sin(2 * np.pi * np.cumsum(f) / SR) * np.exp(-tt / 0.11)
                strength = 1.0 if k % 4 == 0 else (0.55 if k % 2 == 0 else 0.0)
                perc[i0:i0 + m] += kick * strength
            k += 1
        tx = np.array([p[0] for p in tension])
        ty = np.array([p[1] for p in tension])
        tcurve = np.interp(t, tx, ty)
        bgm = (pad * (0.35 + 0.65 * tcurve) + perc * 0.5 * tcurve)
        tail = np.minimum(1, (dur - t) / 1.3)
        bgm *= np.clip(tail, 0, 1)
        return (bgm / (np.max(np.abs(bgm)) + 1e-9) * 0.6).astype(np.float32)

    # ---- captions (ASS) ----
    def build_ass(self, words: list[dict], script: ScriptPackage, shots: list[Shot], path: Path, *, fontsize: int = 68,
                  margin_v: int = 390) -> list[dict]:
        emph = {w.lower().strip(".,!?\"'") for w in script.emphasis_words}
        stop = {"a", "an", "the", "of", "to", "in", "and", "but", "or", "his", "her", "their", "with", "for", "on", "at", "is", "was"}
        chunks: list[list[dict]] = []
        cur: list[dict] = []
        for i, w in enumerate(words):
            cur.append(w)
            punct = bool(re.search(r"[.,!?;:]$", w["w"]))
            remaining = len(words) - i - 1
            gap = (words[i + 1]["start"] - w["end"]) if remaining else 9
            limit = 3 if len(cur) >= 3 else 4
            if (punct and len(cur) >= 2) or len(cur) >= 4 or gap > 0.5 or (len(cur) >= limit and remaining != 1):
                if cur[-1]["w"].lower().strip(".,!?") in stop and remaining and len(cur) < 4:
                    continue
                chunks.append(cur)
                cur = []
        if cur:
            if chunks and len(cur) == 1 and len(chunks[-1]) < 4:
                chunks[-1].extend(cur)
            else:
                chunks.append(cur)
        hdr = f"""[Script Info]
ScriptType: v4.00+
PlayResX: {OUT_W}
PlayResY: {OUT_H}
WrapStyle: 0
ScaledBorderAndShadow: yes

[V4+ Styles]
Format: Name,Fontname,Fontsize,PrimaryColour,SecondaryColour,OutlineColour,BackColour,Bold,Italic,Underline,StrikeOut,ScaleX,ScaleY,Spacing,Angle,BorderStyle,Outline,Shadow,Alignment,MarginL,MarginR,MarginV,Encoding
Style: Zelva,DejaVu Sans,{fontsize},&H004DD8FF,&H004DD8FF,&H00000000,&H80000000,-1,0,0,0,100,100,0,0,1,5,3,2,60,60,{margin_v},1
Style: Callout,DejaVu Sans,52,&H00F7EDE2,&H00F7EDE2,&H00000000,&H80000000,-1,0,0,0,100,100,2,0,1,4,2,8,60,60,250,1

[Events]
Format: Layer,Start,End,Name,Style,MarginL,MarginR,MarginV,Effect,Text
"""
        lines = []
        meta = []
        for ci, ch in enumerate(chunks):
            st = ch[0]["start"]
            en = ch[-1]["end"] + 0.12
            if ci + 1 < len(chunks):
                en = min(en, chunks[ci + 1][0]["start"] - 0.01)
            en = max(en, st + 0.25)
            txt = " ".join((w["w"].upper() if w["w"].lower().strip(".,!?\"'") in emph else w["w"]) for w in ch)
            txt = txt.replace("{", "(").replace("}", ")")
            lines.append(f"Dialogue: 0,{sec_to_ass(st)},{sec_to_ass(en)},Zelva,,0,0,0,,{{\\fscx92\\fscy92\\t(0,80,\\fscx100\\fscy100)}}{txt}")
            meta.append({"start": st, "end": en, "words": len(ch)})
        for s in shots:
            if s.callout.strip():
                lines.append(f"Dialogue: 1,{sec_to_ass(s.start_sec + 0.2)},{sec_to_ass(min(s.end_sec, s.start_sec + 2.4))},Callout,,0,0,0,,{s.callout.strip().upper()[:28]}")
        path.write_text(hdr + "\n".join(lines) + "\n", encoding="utf-8")
        return meta

    def master(self, work: Path, silent_video: Path, voice: np.ndarray, sfx_track: np.ndarray, bgm: np.ndarray, ass_name: str,
               out_path: Path, *, duck_ratio: float = 6, bgm_gain: float = 0.35) -> None:
        def w(name: str, arr: np.ndarray, n: int) -> None:
            a = np.zeros(n, dtype=np.float32)
            a[: min(n, len(arr))] = arr[:n]
            (work / name).write_bytes(wav_bytes(a))
        total = int(media_duration(silent_video) * SR)
        w("voice.wav", voice, total)
        w("sfx.wav", sfx_track, total)
        w("bgm.wav", bgm, total)
        fc = (f"[0:v]ass={ass_name}:fontsdir=/usr/share/fonts[v];[1:a]asplit=2[vsc][vmix];[3:a]volume={bgm_gain}[bg];"
              f"[bg][vsc]sidechaincompress=threshold=0.03:ratio={duck_ratio}:attack=40:release=280[bgd];"
              "[2:a]volume=-6dB[sf];[vmix][sf][bgd]amix=inputs=3:normalize=0:duration=longest[mx];"
              f"[mx]loudnorm=I=-14:TP=-1.5:LRA=11,aformat=channel_layouts=stereo:sample_rates={SR}[a]")
        sh(["ffmpeg", "-y", "-v", "error", "-i", silent_video.name, "-i", "voice.wav", "-i", "sfx.wav", "-i", "bgm.wav",
            "-filter_complex", fc, "-map", "[v]", "-map", "[a]",
            "-c:v", "libx264", "-preset", "medium", "-crf", "18", "-pix_fmt", "yuv420p", "-r", str(FPS), "-movflags", "+faststart",
            "-c:a", "aac", "-b:a", "192k", "-ar", str(SR), "-t", f"{total / SR:.3f}", str(out_path)], cwd=str(work), timeout=1200)


# ----------------------------------------------------------------------------------------------
# Shot director (embedded shot-director skill)
# ----------------------------------------------------------------------------------------------
class ShotDirectorPlanner:
    def __init__(self, gem: GoogleAIStudioClient):
        self.gem = gem

    def clocks(self, script: ScriptPackage, tl: Timeline, tail: float) -> dict:
        beat = 60.0 / script.bpm
        return {"story_time": script.story_time, "screen_time": tl.duration, "total": tl.duration + tail,
                "bpm": script.bpm, "beat_sec": beat, "bar_sec": 240.0 / script.bpm}

    def plan(self, script: ScriptPackage, tl: Timeline, clocks: dict, seed_key: str) -> Plan:
        chars = "\n".join(f"- {c.id}: {c.name} :: {c.anchor}" for c in script.characters)
        timed = "\n".join(f"[{s['start']:.2f}-{s['end']:.2f}] {s['speaker']} ({s['pause']}): {s['text']}" for s in tl.spans)
        prompt = f"""You are a film director planning a vertical 9:16 retro 2.5D animated Short. Voice timeline (seconds):
{timed}
Total screen time {clocks['total']:.2f}s (speech ends {tl.duration:.2f}s, then a {clocks['total'] - tl.duration:.1f}s musical tail). BPM {script.bpm} (beat {clocks['beat_sec']:.3f}s).
Characters (use anchors verbatim in image prompts):
{chars}

RULES (shot-director):
- 24-36 contiguous shots covering 0..{clocks['total']:.2f}s. Shot length compresses toward the climax: hook 1.8-2.5s, setup 2.6-3.4s, montage 1.4-2.0s, climax 0.9-1.6s, ONE static held-stillness shot (held=true, camera static_hold, ~1.2s) just before the reveal, resolution 2.8-3.5s.
- beat is one of {BEATS}. Frame 0 is a fully composed vivid poster frame (never black).
- Each shot: ONE main move from {MOVES} (two max only with an explicit trigger). Seal it: start_frame_pose, end_frame_pose, speed_curve (smooth|linear|discrete|bezier), holds (what stays anchored). Never confuse dolly_push_in (camera moves) with zoom_in_optical (FOV). Prefer vertical-friendly moves (tilt_up, pedestal_up, crane_rise_reveal, dolly_push_in, dolly_pull_out, overhead_pullback). Faces/eyes close and slow.
- shot_size in {SHOT_SIZES}; every WS/EWS has scale_reference {{"object":"","reference":""}} (tiny human next to something huge).
- angle_and_height: eye_level|low_angle_heroic|high_angle_pit|dutch_tension|birds_eye_overhead. lens_and_focus: {{"focal_mm":24|35|50|85,"dof_plane":"..."}}.
- screen_direction L_TO_R or R_TO_L, held consistent within a sequence. sound_cut_cue = event the cut lands on.
- sfx entries only for real on-screen events: {{"name": one of {SFX_NAMES}, "at_offset": seconds relative to shot start}}. impact=true on shocks/twist.
- props subset of {PROP_NAMES} matching the scene (coins for gold, rain/thunder for storms, waves for sea, lantern/dust/godrays for interiors, pillars/beams for architecture). crowd 0-4 when many extras.
- mood warm|cool. callout: optional 2-3 word editorial title or day marker ("DAY 6","70-DAY TRIP"), else "".
- 10-14 plates total. kind "background" (wide scene, no foreground character focus) or "portrait" (single character face/bust, eyes upper third, centered, plain simple background; set character_id). Each plate "prompt" describes ONLY the scene/character content (style suffix is added automatically; include the full character anchor for portraits). Reuse plates across shots via camera framing.
- plate_id = background plate for the shot; subject_plate_id = a portrait plate id or "" if no character close-up.
JSON: {{"plates":[{{"id":"p1","kind":"background","prompt":"","character_id":""}}],"shots":[{{"id":1,"start_sec":0,"end_sec":2.2,"beat":"hook","subject_and_action":"","shot_size":"CU","scale_reference":null,"angle_and_height":"eye_level","lens_and_focus":{{"focal_mm":50,"dof_plane":"eyes"}},"camera_move":{{"name":"dolly_push_in","start_frame_pose":"","end_frame_pose":"","speed_curve":"smooth","holds":"","trigger":""}},"screen_direction":"L_TO_R","sound_cut_cue":"","sfx":[],"plate_id":"p1","subject_plate_id":"","props":[],"mood":"warm","callout":"","crowd":0,"impact":false,"held":false}}]}}"""
        try:
            plan: Plan = self.gem.generate_json(prompt, Plan, temperature=0.8)
            if len(plan.shots) < 12 or len(plan.plates) < 4:
                raise PipelineError(f"plan too thin ({len(plan.shots)} shots / {len(plan.plates)} plates)")
        except Exception as e:  # noqa: BLE001
            log.warning("Gemini shot plan unusable (%s); using deterministic planner", str(e)[:200])
            plan = self.fallback_plan(script, tl, clocks)
        return self.normalize(plan, script, tl, clocks)

    def fallback_plan(self, script: ScriptPackage, tl: Timeline, clocks: dict) -> Plan:
        total = clocks["total"]
        plates: list[Plate] = []
        anchors = {c.id: c.anchor for c in script.characters}
        narr = [s for s in tl.spans]
        step = max(1, len(narr) // 8)
        for i in range(0, len(narr), step):
            if len(plates) >= 8:
                break
            plates.append(Plate(id=f"p{len(plates) + 1}", kind="background", prompt=f"Wide dramatic scene: {narr[i]['text']}"))
        for c in script.characters[:4]:
            plates.append(Plate(id=f"p{len(plates) + 1}", kind="portrait", character_id=c.id,
                                prompt=f"Close portrait, eyes in upper third, plain simple background. {c.anchor}"))
        bgs = [p.id for p in plates if p.kind == "background"]
        ports = [p.id for p in plates if p.kind == "portrait"]
        shots, t, i = [], 0.0, 0
        cyc = ["dolly_push_in", "tilt_up", "pedestal_up", "crane_rise_reveal", "dolly_pull_out", "parallax_depth_drift", "tilt_down"]
        while t < total - 0.3:
            frac = t / total
            beat = "hook" if frac < 0.06 else "context" if frac < 0.2 else "twist_setup" if frac < 0.34 else "escalation" if frac < 0.55 \
                else "climax_reversal" if frac < 0.74 else "payoff" if frac < 0.88 else "resolution"
            lo, hi = PHASE_DUR[beat]
            d = (lo + hi) / 2
            shots.append(Shot(id=i + 1, start_sec=t, end_sec=min(total, t + d), beat=beat,
                              subject_and_action="Characters hold the tense moment; slow facial emphasis",
                              shot_size="CU" if i % 3 == 0 else "MS", camera_move=MoveSpec(name=cyc[i % len(cyc)], holds="subject eyes"),
                              plate_id=bgs[i % len(bgs)] if bgs else plates[0].id,
                              subject_plate_id=ports[i % len(ports)] if ports and i % 2 == 0 else "",
                              props=["dust", "godrays"] if i % 2 else ["dust"], mood="cool" if beat in ("escalation", "climax_reversal") else "warm"))
            t += d
            i += 1
        if shots:
            shots[-1].end_sec = total
        return Plan(plates=plates, shots=shots)

    def normalize(self, plan: Plan, script: ScriptPackage, tl: Timeline, clocks: dict) -> Plan:
        total, beat = clocks["total"], clocks["beat_sec"]
        shots = sorted(plan.shots, key=lambda s: s.start_sec)
        plate_ids = {p.id for p in plan.plates}
        # contiguity
        shots[0].start_sec = 0.0
        for a, b in zip(shots, shots[1:]):
            a.end_sec = b.start_sec
        shots[-1].end_sec = total
        # merge too-short shots
        merged: list[Shot] = []
        for s in shots:
            if merged and (s.end_sec - s.start_sec) < 0.5:
                merged[-1].end_sec = s.end_sec
            else:
                merged.append(s)
        # split too-long shots
        final: list[Shot] = []
        for s in merged:
            d = s.end_sec - s.start_sec
            if d > 4.4:
                mid = s.start_sec + d / 2
                s2 = s.model_copy(deep=True)
                s.end_sec, s2.start_sec = mid, mid
                s2.camera_move.name = VERTICAL_FRIENDLY[(len(final)) % len(VERTICAL_FRIENDLY)]
                s2.sfx, s2.callout, s2.impact = [], "", False
                final += [s, s2]
            else:
                final.append(s)
        shots = final
        # snap non-dialogue cuts to beat grid (+/-0.18s)
        starts = [sp["start"] for sp in tl.spans]
        for i in range(1, len(shots)):
            b = shots[i].start_sec
            if any(abs(b - st) < 0.1 for st in starts):
                continue
            snap = round(b / beat) * beat
            if abs(snap - b) <= 0.18 and shots[i - 1].start_sec + 0.5 < snap < (shots[i].end_sec - 0.5):
                shots[i].start_sec = snap
                shots[i - 1].end_sec = snap
        # validation of each shot
        lateral_count = 0
        for i, s in enumerate(shots):
            s.id = i + 1
            s.callout = str(s.callout or "")
            s.sound_cut_cue = str(s.sound_cut_cue or "")
            s.plate_id = str(s.plate_id or "")
            s.subject_plate_id = str(s.subject_plate_id or "")
            s.camera_move.holds = str(s.camera_move.holds or "")
            s.camera_move.trigger = str(s.camera_move.trigger or "")
            if not isinstance(s.lens_and_focus, dict):
                s.lens_and_focus = {}
            if s.scale_reference is not None and not isinstance(s.scale_reference, dict):
                s.scale_reference = {"object": str(s.scale_reference), "reference": ""}
            if s.shot_size not in SHOT_SIZES:
                s.shot_size = "MS"
            if s.beat not in BEATS:
                s.beat = "context"
            mv = s.camera_move.name
            if mv not in MOVES:
                close = difflib.get_close_matches(mv, MOVES, n=1, cutoff=0.4)
                mv = close[0] if close else "dolly_push_in"
            if mv in LATERAL:
                lateral_count += 1
                if lateral_count / (i + 1) > 0.3:
                    mv = LATERAL_TO_VERT[mv]
            s.camera_move.name = mv
            if s.camera_move.speed_curve not in ("smooth", "linear", "discrete", "bezier"):
                s.camera_move.speed_curve = "smooth"
            if not s.camera_move.holds:
                s.camera_move.holds = "primary subject stays anchored in frame"
            if s.camera_move.trigger == "" and "+" in s.camera_move.name:
                s.camera_move.name = s.camera_move.name.split("+")[0]
            if s.shot_size in ("WS", "EWS") and not s.scale_reference:
                s.scale_reference = {"object": "tiny human silhouettes", "reference": "against the vast environment"}
            if s.plate_id not in plate_ids:
                s.plate_id = plan.plates[0].id
            if s.subject_plate_id and s.subject_plate_id not in plate_ids:
                s.subject_plate_id = ""
            s.props = [p for p in s.props if p in PROP_NAMES]
            s.sfx = [e for e in s.sfx if isinstance(e, dict) and e.get("name") in SFX_NAMES]
            s.crowd = max(0, min(4, s.crowd))
            s.mood = s.mood if s.mood in ("warm", "cool") else "warm"
            if not s.sound_cut_cue:
                s.sound_cut_cue = "cut on beat"
        # Frame 0 poster rule
        shots[0].beat = "hook"
        if shots[0].camera_move.name in ("whip_pan_transition", "dolly_zoom_vertigo"):
            shots[0].camera_move.name = "dolly_push_in"
        # held stillness before the reveal
        if not any(s.held for s in shots):
            idx = next((i for i, s in enumerate(shots) if s.beat == "climax_reversal"), int(len(shots) * 0.72))
            idx = max(1, min(idx, len(shots) - 2))
            s = shots[idx - 1]
            s.held = True
        for s in shots:
            if s.held:
                s.camera_move = MoveSpec(name="static_hold", speed_curve="linear", holds="entire frame frozen: held breath before reveal")
        plan.shots = shots
        durs: dict[str, list[float]] = {}
        for s in shots:
            durs.setdefault(s.beat, []).append(s.end_sec - s.start_sec)
        log.info("Shots: %d | avg length by beat: %s", len(shots), {k: round(sum(v) / len(v), 2) for k, v in durs.items()})
        return plan


# ----------------------------------------------------------------------------------------------
# Three.js r186 stage (embedded threejs-animation skill)
# ----------------------------------------------------------------------------------------------
STAGE_HTML = r"""<!doctype html>
<html><head><meta charset="utf-8"><title>zelva stage</title>
<style>html,body{margin:0;background:#000;overflow:hidden}canvas{display:block}</style>
<script type="importmap">{"imports":{"three":"https://cdn.jsdelivr.net/npm/three@__THREE__/build/three.module.js","three/addons/":"https://cdn.jsdelivr.net/npm/three@__THREE__/examples/jsm/"}}</script>
</head><body>
<script id="data" type="application/json">__DATA__</script>
<script type="module">
import * as THREE from 'three';
import * as SkeletonUtils from 'three/addons/utils/SkeletonUtils.js';
const D = JSON.parse(document.getElementById('data').textContent);
const Q = new URLSearchParams(location.search);
const SAFE = Q.has('safe');           // repair mode: no custom shaders / props / morph overrides
const D2R = Math.PI/180;
window.__SCENE_READY__ = false;
window.__ERRORS__ = [];
window.addEventListener('error', e => window.__ERRORS__.push(String(e.message)));

const renderer = new THREE.WebGLRenderer({antialias:true, preserveDrawingBuffer:true});
renderer.setPixelRatio(1); renderer.setSize(D.rw, D.rh);
renderer.outputColorSpace = THREE.SRGBColorSpace;
renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = 1.05;
document.body.appendChild(renderer.domElement);
const pal = D.palette;
const scene = new THREE.Scene(); scene.background = new THREE.Color(pal.shadow);
const CAMZ = 8.0, MAXD = 9.4, MAXFOV = 56;
const camera = new THREE.PerspectiveCamera(40, D.rw/D.rh, 0.1, 100);
camera.position.set(0,0,CAMZ); scene.add(camera);
const planeH = z => 2*(MAXD - z)*Math.tan(MAXFOV/2*D2R)*1.06;

// ---- lights ----
const key = new THREE.DirectionalLight(pal.warm, 2.2); key.position.set(3,5,6); key.name='keyLight'; scene.add(key);
scene.add(new THREE.HemisphereLight(pal.sky, pal.shadow, 1.1));
const rim = new THREE.PointLight(pal.gold, 40, 30); rim.position.set(-2.5,1.5,2); scene.add(rim);

// ---- helper textures ----
const toonGrad = new THREE.DataTexture(new Uint8Array([70,70,70,255, 150,150,150,255, 255,255,255,255]),3,1);
toonGrad.minFilter = toonGrad.magFilter = THREE.NearestFilter; toonGrad.needsUpdate = true;
function canvasTex(w,h,fn){const c=document.createElement('canvas');c.width=w;c.height=h;fn(c.getContext('2d'),w,h);const t=new THREE.CanvasTexture(c);return t;}
const featherEllipse = canvasTex(256,256,(g,w,h)=>{const r=g.createRadialGradient(w/2,h/2,w*0.18,w/2,h/2,w*0.5);r.addColorStop(0,'#fff');r.addColorStop(0.75,'#fff');r.addColorStop(1,'#000');g.fillStyle=r;g.fillRect(0,0,w,h);});
const featherSides = canvasTex(256,256,(g,w,h)=>{const l=g.createLinearGradient(0,0,w,0);l.addColorStop(0,'#fff');l.addColorStop(0.2,'#fff');l.addColorStop(0.32,'#000');l.addColorStop(0.68,'#000');l.addColorStop(0.8,'#fff');l.addColorStop(1,'#fff');g.fillStyle=l;g.fillRect(0,0,w,h);g.globalCompositeOperation='destination-in';const v=g.createLinearGradient(0,0,0,h);v.addColorStop(0,'rgba(0,0,0,0)');v.addColorStop(0.15,'#000');v.addColorStop(0.85,'#000');v.addColorStop(1,'rgba(0,0,0,0)');g.fillStyle=v;g.fillRect(0,0,w,h);});

// ---- textures ----
const loader = new THREE.TextureLoader();
const tex = {};
await Promise.all(Object.entries(D.plates).map(async ([id,url]) => {
  try { const t = await loader.loadAsync(url); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4; tex[id] = t; }
  catch(e){ window.__ERRORS__.push('plate load failed '+url); }
}));
const fallbackTex = canvasTex(64,128,(g,w,h)=>{const l=g.createLinearGradient(0,0,0,h);l.addColorStop(0,pal.sky);l.addColorStop(1,pal.shadow);g.fillStyle=l;g.fillRect(0,0,w,h);});
fallbackTex.colorSpace = THREE.SRGBColorSpace;
const T = id => tex[id] || fallbackTex;

// ---- builders ----
function plane(map, z, scale=1, alphaMap=null){
  const h = planeH(z)*scale, w = h*9/16;
  const m = new THREE.MeshBasicMaterial({map, transparent: !!alphaMap, alphaMap, toneMapped:false, depthWrite:false});
  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(w,h), m); mesh.position.z = z; mesh.frustumCulled = false; return mesh;
}
function subjectGeo(){
  const g = new THREE.PlaneGeometry(1,1,10,14); const p = g.attributes.position; const n = p.count;
  const mk = (name, fn) => { const a = new Float32Array(p.array); for(let i=0;i<n;i++){ const x=p.getX(i), y=p.getY(i); const r=fn(x,y); a[i*3]=r[0]; a[i*3+1]=r[1]; } const at = new THREE.Float32BufferAttribute(a,3); at.name = name; return at; };
  const squash = mk('squash',(x,y)=>[x*1.06, (y+0.5)*0.94-0.5]);
  const pop    = mk('pop',(x,y)=>[x*1.09, y*1.09]);
  const breathe= mk('breathe',(x,y)=>[x, y + 0.012*(y+0.5)]);
  const jaw    = mk('jaw',(x,y)=>{ const d=Math.hypot(x, (y-0.06)*1.6); const k=Math.max(0,1-d/0.2); return [x, y-0.018*k*(y<0.07?1:0.2)]; });
  g.morphAttributes.position = [squash,pop,breathe,jaw]; return g;
}
function toon(geo, color, outline=1.05){
  const grp = new THREE.Group();
  const m = new THREE.Mesh(geo, new THREE.MeshToonMaterial({color, gradientMap: toonGrad}));
  grp.add(m);
  const o = new THREE.Mesh(geo, new THREE.MeshBasicMaterial({color:0x000000, side:THREE.BackSide})); o.scale.setScalar(outline); grp.add(o);
  grp.children.forEach(c=>c.frustumCulled=false); return grp;
}
const rng = s => { let a = s>>>0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a>>>15, 1|a); t = t + Math.imul(t ^ t>>>7, 61|t) ^ t; return ((t ^ t>>>14)>>>0)/4294967296; }; };

function buildProps(names, seed, upd){
  const g = new THREE.Group(); const R = rng(seed*977+13);
  if(SAFE) return g;
  if(names.includes('pillars')) for(const sx of [-1,1]){ const p = toon(new THREE.CylinderGeometry(0.7,0.8,13,10), pal.accent); p.position.set(sx*3.5,0,-3.2); g.add(p); }
  if(names.includes('beams')){ const b = toon(new THREE.BoxGeometry(9,0.38,0.38), pal.shadow); b.position.set(0,3.1,-2.4); g.add(b); }
  if(names.includes('coins')){ const piles = []; for(let k=0;k<5;k++){ const pile=new THREE.Group(); const hgt=4+Math.floor(R()*6); for(let j=0;j<hgt;j++){ const c=toon(new THREE.CylinderGeometry(0.34,0.34,0.06,14), pal.gold, 1.12); c.position.y=j*0.065; c.rotation.y=R()*3; pile.add(c);} pile.position.set(-1.8+k*0.9+(R()-0.5)*0.3,-2.6,1.2-R()*0.8); g.add(pile); piles.push(pile);} upd.push(t=>{piles.forEach((p,i)=>{p.rotation.y=t*0.4+i;});}); }
  if(names.includes('lantern')){ const l = new THREE.Mesh(new THREE.SphereGeometry(0.22,14,10), new THREE.MeshBasicMaterial({color:pal.gold})); l.position.set(2.1,1.2,1.4); l.frustumCulled=false; const pl = new THREE.PointLight(pal.warm, 25, 14); pl.position.copy(l.position); g.add(l, pl); upd.push(t=>{ pl.intensity = 22 + 6*Math.sin(t*9+seed) + 3*Math.sin(t*23); }); }
  if(names.includes('rain')){ const N=140; const im = new THREE.InstancedMesh(new THREE.BoxGeometry(0.012,0.55,0.012), new THREE.MeshBasicMaterial({color:0xcfe3ff,transparent:true,opacity:0.55}), N); im.frustumCulled=false; const ph=[]; for(let i=0;i<N;i++) ph.push([ (R()-0.5)*9, R()*9, -5+R()*7, 6+R()*5 ]); const m4=new THREE.Matrix4(); upd.push(t=>{ for(let i=0;i<N;i++){ const [x,y0,z,sp]=ph[i]; const y = 4.5 - ((y0 + t*sp) % 9); m4.makeTranslation(x+y*0.08,y,z); im.setMatrixAt(i,m4);} im.instanceMatrix.needsUpdate=true; }); g.add(im); }
  if(names.includes('waves')){ const geo=new THREE.PlaneGeometry(12,3,24,6); const w=toon(geo, pal.shadow,1.0); w.rotation.x=-1.2; w.position.set(0,-2.9,-1.2); const mesh=w.children[0]; const base=geo.attributes.position.array.slice(); upd.push(t=>{ const p=geo.attributes.position; for(let i=0;i<p.count;i++){ p.setZ(i, Math.sin(base[i*3]*1.3+t*2)*0.14 + Math.cos(base[i*3+1]*2+t*1.6)*0.08);} p.needsUpdate=true; geo.computeVertexNormals(); }); g.add(w); }
  if(names.includes('godrays')){ const mat = new THREE.ShaderMaterial({transparent:true,depthWrite:false,blending:THREE.AdditiveBlending,side:THREE.DoubleSide,uniforms:{uTime:{value:0},uColor:{value:new THREE.Color(pal.gold)}},vertexShader:'varying vec2 vUv;void main(){vUv=uv;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}',fragmentShader:'varying vec2 vUv;uniform float uTime;uniform vec3 uColor;void main(){float n=0.5+0.5*sin(vUv.x*38.+uTime*0.7)*sin(vUv.x*17.-uTime*0.4);float a=smoothstep(0.,1.,1.-vUv.y)*0.16*n;gl_FragColor=vec4(uColor,a);}'}); const cone=new THREE.Mesh(new THREE.ConeGeometry(2.4,10,28,1,true),mat); cone.position.set(2.8,2.4,-2.5); cone.rotation.z=0.5; cone.frustumCulled=false; g.add(cone); upd.push(t=>{mat.uniforms.uTime.value=t;}); }
  if(names.includes('dust')){ const N=90; const pos=new Float32Array(N*3), sd=new Float32Array(N); for(let i=0;i<N;i++){pos[i*3]=(R()-0.5)*7;pos[i*3+1]=(R()-0.5)*8;pos[i*3+2]=-3+R()*5;sd[i]=R();} const geo=new THREE.BufferGeometry(); geo.setAttribute('position',new THREE.BufferAttribute(pos,3)); geo.setAttribute('seed',new THREE.BufferAttribute(sd,1)); const mat=new THREE.ShaderMaterial({transparent:true,depthWrite:false,blending:THREE.AdditiveBlending,uniforms:{uTime:{value:0},uColor:{value:new THREE.Color(pal.gold)}},vertexShader:'attribute float seed;uniform float uTime;varying float vA;void main(){vec3 p=position;p.y+=mod(uTime*0.18+seed*6.,1.)*1.5;p.x+=sin(uTime*0.6+seed*30.)*0.25;vA=0.4+0.6*sin(uTime*1.3+seed*40.)*0.5+0.5*0.2;vec4 mv=modelViewMatrix*vec4(p,1.);gl_PointSize=34./-mv.z;gl_Position=projectionMatrix*mv;}',fragmentShader:'uniform vec3 uColor;varying float vA;void main(){float d=length(gl_PointCoord-0.5);if(d>0.5)discard;gl_FragColor=vec4(uColor,vA*0.5*(1.-d*2.));}'}); const pts=new THREE.Points(geo,mat); pts.frustumCulled=false; g.add(pts); upd.push(t=>{mat.uniforms.uTime.value=t;}); }
  g.traverse(o=>o.frustumCulled=false); return g;
}

// ---- camera moves (22 sealed moves) ----
function moveEnds(name, dir, fov0, id){
  const B = {x:0,y:0,z:CAMZ,pitch:0,yaw:0,roll:0,fov:fov0};
  const mk = (a,b)=>[Object.assign({},B,a), Object.assign({},B,b)];
  const s = dir==='R_TO_L' ? -1 : 1;
  const R = CAMZ;
  switch(name){
    case 'static_hold': return mk({}, {});
    case 'dolly_push_in': return mk({z:CAMZ+0.3}, {z:CAMZ-1.7});
    case 'dolly_pull_out': return mk({z:CAMZ-1.5}, {z:CAMZ+0.9});
    case 'truck_left': return mk({x:0.7}, {x:-0.7});
    case 'truck_right': return mk({x:-0.7}, {x:0.7});
    case 'pedestal_up': return mk({y:-0.6}, {y:0.6});
    case 'pedestal_down': return mk({y:0.6}, {y:-0.6});
    case 'pan_left': return mk({yaw:-4*D2R}, {yaw:4*D2R});
    case 'pan_right': return mk({yaw:4*D2R}, {yaw:-4*D2R});
    case 'tilt_up': return mk({pitch:-4*D2R}, {pitch:4*D2R});
    case 'tilt_down': return mk({pitch:4*D2R}, {pitch:-4*D2R});
    case 'zoom_in_optical': return mk({fov:fov0*1.18}, {fov:fov0*0.72});
    case 'crane_rise_reveal': return mk({y:-0.7,pitch:4*D2R}, {y:1.0,pitch:-2*D2R});
    case 'crane_drop_descent': return mk({y:1.0,pitch:-3*D2R}, {y:-0.5,pitch:2*D2R});
    case 'orbit_arc_left': { const a=6*D2R; return mk({x:R*Math.sin(a),z:R*Math.cos(a),yaw:a}, {x:-R*Math.sin(a),z:R*Math.cos(a),yaw:-a}); }
    case 'orbit_arc_right': { const a=6*D2R; return mk({x:-R*Math.sin(a),z:R*Math.cos(a),yaw:-a}, {x:R*Math.sin(a),z:R*Math.cos(a),yaw:a}); }
    case 'whip_pan_transition': return mk({yaw:0}, {yaw:s*-16*D2R, fov:fov0*1.1});
    case 'dolly_zoom_vertigo': { const d2=CAMZ-2.4; const f2=2*Math.atan(Math.tan(fov0*D2R/2)*d2/CAMZ)/D2R; const f2b=2*Math.atan(Math.tan(fov0*D2R/2)*CAMZ/d2)/D2R; return mk({z:CAMZ, fov:fov0}, {z:d2, fov:Math.min(60,f2b)}); }
    case 'handheld_tension': return mk({}, {});
    case 'low_track_chase': return mk({x:s*0.8,y:-1.1,z:CAMZ+0.3,roll:-1.5*D2R}, {x:-s*0.8,y:-1.0,z:CAMZ-0.7,roll:1.5*D2R});
    case 'overhead_pullback': return mk({y:1.5,z:CAMZ-1.2,pitch:-9*D2R}, {y:0,z:CAMZ+0.8,pitch:0});
    case 'parallax_depth_drift': return mk({x:-s*0.4,yaw:s*1.5*D2R}, {x:s*0.4,yaw:-s*1.5*D2R});
    default: return mk({}, {});
  }
}
const eul = new THREE.Euler(0,0,0,'YXZ'); const qa = new THREE.Quaternion();
function qOf(p){ eul.set(p.pitch,p.yaw,p.roll,'YXZ'); qa.setFromEuler(eul); return [qa.x,qa.y,qa.z,qa.w]; }
function camClip(S){
  const dur = S.end-S.start; const [a,b] = moveEnds(S.move, S.dir, S.fov, S.id);
  let times=[0,dur], pos=[a.x,a.y,a.z,b.x,b.y,b.z], quat=[...qOf(a),...qOf(b)], fov=[a.fov,b.fov];
  if(S.move==='handheld_tension'){ const R=rng(S.id*31+5); times=[]; pos=[]; quat=[]; fov=[]; const n=Math.max(2,Math.ceil(dur/0.1)); for(let i=0;i<=n;i++){ times.push(Math.min(dur,i*dur/n)); const p={x:(R()-0.5)*0.07,y:(R()-0.5)*0.07,z:CAMZ-0.5*i/n,pitch:(R()-0.5)*1.0*D2R,yaw:(R()-0.5)*1.0*D2R,roll:(R()-0.5)*0.8*D2R}; pos.push(p.x,p.y,p.z); quat.push(...qOf(p)); fov.push(S.fov); } }
  const tr = [new THREE.VectorKeyframeTrack('.position',times,pos), new THREE.QuaternionKeyframeTrack('.quaternion',times,quat)];
  const ftr = new THREE.NumberKeyframeTrack('.fov',times,fov);
  const curve = S.curve;
  const interp = c => c==='linear'?THREE.InterpolateLinear : c==='discrete'?THREE.InterpolateDiscrete : THREE.InterpolateSmooth;
  if(times.length===2 && (curve==='bezier' || S.move==='whip_pan_transition' || S.move==='dolly_zoom_vertigo')){
    ftr.setInterpolation(THREE.InterpolateBezier);
    ftr.settings = { inTangents:[0,fov[0], dur*0.6,fov[1]], outTangents:[dur*0.4,fov[0], dur,fov[1]] };
    tr.forEach(t=>t.setInterpolation(THREE.InterpolateSmooth));
  } else { [...tr,ftr].forEach(t=>t.setInterpolation(times.length>2?THREE.InterpolateLinear:interp(curve))); }
  const clip = new THREE.AnimationClip('cam_'+S.id, dur, [...tr, ftr]);
  if(!clip.validate()) throw new Error('invalid camera clip '+S.id);
  clip.optimize(); return clip;
}

// ---- shots ----
const shots = D.shots; const camMixer = new THREE.AnimationMixer(camera);
const sceneMixerRoot = scene; const visTracks = [];
const talk = {jaw:0};
const total = D.duration;
shots.forEach((S,i)=>{
  const grp = new THREE.Group(); grp.name = 'shot_'+S.id; grp.visible = (i===0); S.grp = grp; S.upd = [];
  const bg = plane(T(S.plate), -12); bg.name='bg_'+S.id; grp.add(bg);
  const mid = plane(T(S.plate), -5.5, 1.22, featherSides); mid.name='mid_'+S.id; grp.add(mid);
  if(S.subject){
    const m = new THREE.MeshBasicMaterial({map:T(S.subject), alphaMap:featherEllipse, transparent:true, toneMapped:false, depthWrite:false});
    const h = planeH(0)*0.62; const sm = new THREE.Mesh(subjectGeo(), m); sm.scale.set(h*9/16, h, 1); sm.position.z = 0; sm.name = 'subj_'+S.id; sm.frustumCulled = false; sm.updateMorphTargets(); grp.add(sm); S.subj = sm;
    // morph + sway clips (post-mixer jaw/head overrides applied in render)
    const d = S.end-S.start; const tracks = [new THREE.NumberKeyframeTrack('.morphTargetInfluences[breathe]',[0,d/2,d],[0,1,0])];
    if(S.impact){ const pt = new THREE.NumberKeyframeTrack('.morphTargetInfluences[pop]',[0,0.1,0.35,Math.max(0.4,d)],[0,1,0,0]); pt.setInterpolation(THREE.InterpolateSmooth); tracks.push(pt); const sq = new THREE.NumberKeyframeTrack('.morphTargetInfluences[squash]',[0,0.05,0.12,0.3,Math.max(0.4,d)],[0,0,1,0,0]); sq.setInterpolation(THREE.InterpolateDiscrete); tracks.push(sq); }
    const clip = new THREE.AnimationClip('subj_'+S.id, d, tracks); clip.validate(); clip.optimize();
    S.subjMixer = new THREE.AnimationMixer(sm); const act = S.subjMixer.clipAction(clip); act.setLoop(THREE.LoopOnce,1); act.clampWhenFinished = true; act.play();
    const sway = new THREE.AnimationClip('sway_'+S.id, 2, [new THREE.NumberKeyframeTrack('.position[y]',[0,1,2],[0,0.03,0]), new THREE.NumberKeyframeTrack('.rotation[z]',[0,1,2],[0,0.01,0])]);
    THREE.AnimationUtils.makeClipAdditive(sway); S.subjMixer.clipAction(sway).play();
    // crowd: independent clones with their own rigs/mixers
    S.crowdMixers = [];
    for(let k=0;k<S.crowd;k++){
      const c = SkeletonUtils.clone(sm); c.name = 'crowd_'+S.id+'_'+k; c.frustumCulled = false; c.scale.multiplyScalar(0.5);
      c.position.set((k%2?1:-1)*(1.2+0.5*Math.floor(k/2)), -1.0, -1.4-0.2*k); c.updateMorphTargets(); grp.add(c);
      const cm = new THREE.AnimationMixer(c); const cc = new THREE.AnimationClip('crowd',2,[new THREE.NumberKeyframeTrack('.rotation[z]',[0,1,2],[0,0.04*(k%2?1:-1),0])]); cm.clipAction(cc).play(); S.crowdMixers.push(cm);
    }
  }
  grp.add(buildProps(S.props, S.id, S.upd));
  scene.add(grp);
  // camera action
  S.clip = camClip(S); S.action = camMixer.clipAction(S.clip); S.action.setLoop(THREE.LoopOnce,1); S.action.clampWhenFinished = true;
  // visibility track (scene-level keyframes)
  const times=[], vals=[]; if(S.start>0){times.push(0);vals.push(false);} times.push(S.start); vals.push(true); if(S.end<total){times.push(S.end);vals.push(false);}
  visTracks.push(new THREE.BooleanKeyframeTrack('shot_'+S.id+'.visible',times,vals));
});
const sceneMixer = new THREE.AnimationMixer(scene);
const visClip = new THREE.AnimationClip('visibility', total, visTracks); visClip.validate(); sceneMixer.clipAction(visClip).play();
// light color shifts
const warm = new THREE.Color(pal.warm), cool = new THREE.Color(pal.accent), gold = new THREE.Color(pal.gold);
const lc = new THREE.AnimationClip('light', total, [new THREE.ColorKeyframeTrack('.color',[0,total*0.5,total*0.74,total],[warm.r,warm.g,warm.b, warm.r,warm.g,warm.b, cool.r,cool.g,cool.b, gold.r,gold.g,gold.b])]);
lc.validate(); const lightMixer = new THREE.AnimationMixer(key); lightMixer.clipAction(lc).play();

// foreground ink vignette (z=+2.8)
if(!SAFE){
  const vm = new THREE.ShaderMaterial({transparent:true,depthWrite:false,uniforms:{},vertexShader:'varying vec2 vUv;void main(){vUv=uv;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}',fragmentShader:'varying vec2 vUv;void main(){float d=distance(vUv,vec2(.5));gl_FragColor=vec4(0.,0.,0.,smoothstep(.38,.78,d)*.55);}'});
  const vg = new THREE.Mesh(new THREE.PlaneGeometry(planeH(2.8)*9/16, planeH(2.8)), vm); vg.position.z = 2.8; vg.frustumCulled=false; scene.add(vg);
}

// ---- deterministic frame API ----
let cur = -1;
const shotAt = t => { for(let i=shots.length-1;i>=0;i--) if(t>=shots[i].start-1e-6) return i; return 0; };
const damp = THREE.MathUtils.damp;
window.__RESET__ = () => { talk.jaw = 0; cur = -1; };
window.__RENDER_FRAME__ = (t) => {
  t = Math.max(0, Math.min(t, total-1e-4));
  const i = shotAt(t), S = shots[i], local = t - S.start;
  sceneMixer.setTime(t); lightMixer.setTime(t);
  if(i!==cur){ if(cur>=0) shots[cur].action.stop(); S.action.reset().play(); cur = i; }
  camMixer.setTime(local);                    // exact dt-independent step: immune to CI CPU jitter
  camera.updateProjectionMatrix();
  if(S.subjMixer){ S.subjMixer.setTime(local); S.crowdMixers.forEach(m=>m.setTime(local)); }
  // post-mixer procedural overrides (jaw sync from audio envelope + secondary motion)
  if(S.subj && !SAFE){ const env = D.env[Math.min(D.env.length-1, Math.floor(t*D.fps))]||0; talk.jaw = damp(talk.jaw, env, 20, 1/D.fps);
    const jawIdx = S.subj.morphTargetDictionary['jaw']; if(jawIdx!==undefined) S.subj.morphTargetInfluences[jawIdx] = talk.jaw;
    S.subj.rotation.z += Math.sin(t*2.3)*0.004*talk.jaw; }
  S.upd.forEach(f=>f(t));
  renderer.render(scene, camera);
  return renderer.domElement.toDataURL('image/jpeg', 0.94).split(',')[1];
};
window.__DISPOSE__ = () => { camMixer.stopAllAction(); camMixer.uncacheRoot(camera); shots.forEach(S=>{ if(S.subjMixer){S.subjMixer.stopAllAction(); S.subjMixer.uncacheRoot(S.subj);} }); };

// interactive preview: THREE.Timer + setAnimationLoop (never THREE.Clock)
if(Q.has('preview')){ const timer = new THREE.Timer(); timer.connect(document); let vt = 0; renderer.setAnimationLoop(()=>{ timer.update(); vt = (vt + timer.getDelta()) % total; window.__RENDER_FRAME__(vt); }); }
window.__RENDER_FRAME__(0); window.__SCENE_READY__ = true;
</script></body></html>
"""


class ThreeJSStageBuilder:
    @staticmethod
    def lens_to_fov(mm: float) -> float:
        return max(18.0, min(55.0, 2 * math.degrees(math.atan(12.0 / max(14.0, mm)))))

    def build(self, work: Path, plan: Plan, script: ScriptPackage, tl: Timeline, total: float, plate_files: dict[str, str],
              rw: int, rh: int) -> Path:
        shots = []
        for s in plan.shots:
            try:
                mm = float(s.lens_and_focus.get("focal_mm", 35) or 35)
            except (TypeError, ValueError):
                mm = 35.0
            shots.append({"id": s.id, "start": round(s.start_sec, 4), "end": round(s.end_sec, 4), "move": s.camera_move.name,
                          "curve": s.camera_move.speed_curve, "dir": s.screen_direction, "fov": round(self.lens_to_fov(mm), 2),
                          "plate": s.plate_id, "subject": s.subject_plate_id or None, "props": s.props, "crowd": s.crowd,
                          "impact": bool(s.impact)})
        data = {"fps": FPS, "rw": rw, "rh": rh, "duration": round(total, 4), "palette": PALETTES[script.color_palette_id],
                "plates": plate_files, "shots": shots, "env": [round(e, 3) for e in tl.env]}
        html = STAGE_HTML.replace("__THREE__", THREE_VERSION).replace("__DATA__", json.dumps(data).replace("</", "<\\/"))
        p = work / "stage.html"
        p.write_text(html, encoding="utf-8")
        return p


# ----------------------------------------------------------------------------------------------
# Playwright harness (embedded webapp-testing skill)
# ----------------------------------------------------------------------------------------------
class _QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *a: Any) -> None:  # noqa: D401
        pass

    def do_GET(self) -> None:  # noqa: N802
        if self.path.startswith("/health"):
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b"ok")
            return
        super().do_GET()


class PlaywrightRenderHarness:
    def __init__(self, work: Path):
        self.work = work

    def _serve(self) -> tuple[socketserver.TCPServer, int]:
        handler = functools.partial(_QuietHandler, directory=str(self.work))
        srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        port = srv.server_address[1]
        for _ in range(50):
            try:
                if requests.get(f"http://127.0.0.1:{port}/health", timeout=1).status_code == 200:
                    return srv, port
            except requests.RequestException:
                time.sleep(0.1)
        srv.shutdown()
        srv.server_close()
        raise RenderError("local render server never became ready")

    def render(self, total_frames: int, out_silent: Path, *, safe: bool = False) -> list[Path]:
        from playwright.sync_api import sync_playwright  # noqa: PLC0415
        srv, port = self._serve()
        errors: list[str] = []
        ff = None
        probes: list[Path] = []
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True, args=["--use-gl=angle", "--use-angle=swiftshader", "--enable-webgl",
                                                                "--ignore-gpu-blocklist", "--no-sandbox", "--disable-dev-shm-usage"])
                try:
                    ctx = browser.new_context(viewport={"width": OUT_W, "height": OUT_H}, device_scale_factor=1)
                    page = ctx.new_page()

                    def on_console(msg: Any) -> None:
                        txt = msg.text
                        if msg.type == "error" and re.search(r"shader|WebGLProgram|Failed to load|404|three", txt, re.I):
                            errors.append(f"console.error: {txt[:300]}")
                        elif msg.type in ("warning",) and "THREE.WebGLProgram" in txt:
                            errors.append(f"shader warning: {txt[:300]}")

                    page.on("console", on_console)
                    page.on("pageerror", lambda e: errors.append(f"pageerror: {str(e)[:400]}"))
                    page.goto(f"http://127.0.0.1:{port}/stage.html" + ("?safe=1" if safe else ""), wait_until="load")
                    page.wait_for_load_state("networkidle")
                    try:
                        page.wait_for_function("window.__SCENE_READY__ === true", timeout=90000)
                    except Exception as e:  # noqa: BLE001
                        raise RenderError(f"scene never became ready: {errors[:3] or str(e)[:200]}") from e
                    if errors:
                        raise RenderError("fatal JS/WebGL error during init: " + " | ".join(errors[:3]))
                    # reconnaissance probes: poster, 20/40/60/80%, final
                    pts = [0, 0.2, 0.4, 0.6, 0.8, (total_frames - 1) / total_frames]
                    from PIL import Image  # noqa: PLC0415
                    for k, frac in enumerate(pts):
                        page.evaluate("() => window.__RESET__()")
                        b64 = page.evaluate("(t) => window.__RENDER_FRAME__(t)", frac * total_frames / FPS)
                        pth = self.work / ("frame_0_poster.png" if k == 0 else f"probe_{k}.png")
                        Image.open(io.BytesIO(base64.b64decode(b64))).convert("RGB").save(pth)
                        probes.append(pth)
                    self.verify_probes(probes)
                    page.evaluate("() => window.__RESET__()")
                    ff = subprocess.Popen(["ffmpeg", "-y", "-v", "error", "-f", "image2pipe", "-vcodec", "mjpeg", "-framerate", str(FPS),
                                           "-i", "-", "-vf", f"scale={OUT_W}:{OUT_H}:flags=lanczos", "-c:v", "libx264", "-preset", "veryfast",
                                           "-crf", "14", "-pix_fmt", "yuv420p", str(out_silent)], stdin=subprocess.PIPE, stderr=subprocess.PIPE)
                    t0 = time.time()
                    for i in range(total_frames):
                        b64 = page.evaluate("(t) => window.__RENDER_FRAME__(t)", i / FPS)
                        if errors:
                            raise RenderError("runtime JS/WebGL error at frame %d: %s" % (i, errors[0]))
                        assert ff.stdin is not None
                        ff.stdin.write(base64.b64decode(b64))
                        if i and i % 300 == 0:
                            el = time.time() - t0
                            log.info("render %d/%d frames (%.1f fps, ETA %.0fs)", i, total_frames, i / el, el / i * (total_frames - i))
                    page.evaluate("() => window.__DISPOSE__ && window.__DISPOSE__()")
                    assert ff.stdin is not None
                    ff.stdin.close()
                    rc = ff.wait(timeout=300)
                    if rc != 0:
                        raise RenderError("ffmpeg silent encode failed: " + (ff.stderr.read().decode(errors="replace")[-300:] if ff.stderr else ""))
                    ff = None
                finally:
                    browser.close()
        finally:
            if ff is not None:
                try:
                    ff.kill()
                except Exception:  # noqa: BLE001
                    pass
            srv.shutdown()
            srv.server_close()
        return probes

    @staticmethod
    def verify_probes(paths: list[Path]) -> None:
        from PIL import Image  # noqa: PLC0415
        for p in paths:
            a = np.asarray(Image.open(p).convert("L"), dtype=np.float32)
            if a.mean() <= 12 or a.std() <= 15:
                raise RenderError(f"probe {p.name} looks blank (mean {a.mean():.1f}, std {a.std():.1f})")
        sheet = Image.new("RGB", (6 * 240, 426), "black")
        from PIL import ImageDraw  # noqa: PLC0415
        d = ImageDraw.Draw(sheet)
        for i, p in enumerate(paths):
            im = Image.open(p).convert("RGB").resize((240, 426))
            sheet.paste(im, (i * 240, 0))
            d.text((i * 240 + 6, 6), ["poster", "20%", "40%", "60%", "80%", "final"][i], fill=(255, 216, 77))
        sheet.save(paths[0].parent / "storyboard_contact_sheet.jpg", quality=88)


# ----------------------------------------------------------------------------------------------
# Plates (Cloudflare FLUX) with character consistency
# ----------------------------------------------------------------------------------------------
def make_plates(cf: CloudflareWorkersAIClient, plan: Plan, script: ScriptPackage, work: Path) -> dict[str, str]:
    from PIL import Image, ImageDraw  # noqa: PLC0415
    (work / "plates").mkdir(exist_ok=True)
    pal = PALETTES[script.color_palette_id]
    anchors = {c.id: c.anchor for c in script.characters}
    base_seed = int.from_bytes(secrets.token_bytes(3), "big")
    files: dict[str, str] = {}
    cid_seed: dict[str, int] = {}
    for i, p in enumerate(plan.plates[:14]):
        prompt = p.prompt
        seed = base_seed + i * 101
        if p.character_id and p.character_id in anchors:
            if anchors[p.character_id] not in prompt:
                prompt = f"{anchors[p.character_id]}. {prompt}"
            cid_seed.setdefault(p.character_id, base_seed + 5000 + len(cid_seed) * 977)
            seed = cid_seed[p.character_id]
        palette_words = f"color palette {pal['name']}: {pal['sky']} {pal['shadow']} {pal['warm']} {pal['gold']} {pal['accent']}"
        full = f"{prompt[:900]}. {palette_words}. {STYLE_SUFFIX}"
        path = work / "plates" / f"{p.id}.jpg"
        try:
            img = Image.open(io.BytesIO(cf.image(full, seed % 2_000_000_000))).convert("RGB")
        except Exception as e:  # noqa: BLE001
            log.warning("FLUX plate %s failed (%s) -> procedural gradient plate", p.id, str(e)[:120])
            img = Image.new("RGB", (720, 1280))
            d = ImageDraw.Draw(img)
            c1, c2 = hex_to_rgb(pal["sky"]), hex_to_rgb(pal["shadow"])
            for y in range(1280):
                f = y / 1280
                d.line([(0, y), (720, y)], fill=tuple(int(c1[k] * (1 - f) + c2[k] * f) for k in range(3)))
        w, h = img.size
        target = 9 / 16
        if w / h > target:
            nw = int(h * target)
            img = img.crop(((w - nw) // 2, 0, (w - nw) // 2 + nw, h))
        else:
            nh = int(w / target)
            img = img.crop((0, (h - nh) // 2, w, (h - nh) // 2 + nh))
        img.resize((720, 1280)).save(path, quality=92)
        files[p.id] = f"plates/{p.id}.jpg"
    return files


# ----------------------------------------------------------------------------------------------
# Watch skill: Gemini video auditor
# ----------------------------------------------------------------------------------------------
class VideoWatchAuditor:
    PROMPT = """You are a strict QA reviewer watching a finished vertical Short. Give a timestamped audit and return JSON:
{"score":0-100,"frame0_ok":bool,"hook_matches":bool,"captions_ok":bool,"audio_ok":bool,"style_ok":bool,"findings":["MM:SS issue ..."],"repair_directives":["actionable fix"]}
Check: 1) Does frame 0 (00:00) open on a compelling composed visual (NOT black)? 2) Does the 00:00-00:03 hook visually and audibly match the opening line? 3) Are the yellow bold-outlined lower-third captions crisp, synced to speech, 2-4 words per chunk, unobstructed? 4) Is the audio mix clear (narrator and character voices distinct, SFX aligned to visual events, BGM ducked, no clipping)? 5) Does the look match a retro hand-inked 2.5D/3D cel-shaded comic-animation aesthetic without broken textures, frozen frames or UI overlap?"""

    def __init__(self, gem: GoogleAIStudioClient):
        self.gem = gem

    def audit(self, video: Path, transcript: str, work: Path) -> tuple[AuditResult, str]:
        f = None
        try:
            f = self.gem.upload_video(video)
            text = self.gem.generate([{"file_data": {"mime_type": "video/mp4", "file_uri": f["uri"]}},
                                      {"text": self.PROMPT + f"\nTranscript:\n{transcript[:3000]}"}], temperature=0.2)
            return AuditResult.model_validate(extract_json(text)), "gemini-video"
        except Exception as e:  # noqa: BLE001
            log.error("WATCH_ENGINE_FAILURE: Gemini video watch failed (%s). Running local frame-extraction backup; Gemini did NOT watch the video.",
                      str(e)[:200])
        finally:
            if f:
                self.gem.delete_file(f["name"])  # zero-retention hygiene
        return self.local_audit(video, transcript, work), "local-frames"

    def local_audit(self, video: Path, transcript: str, work: Path) -> AuditResult:
        from PIL import Image  # noqa: PLC0415
        info = ffprobe(video)
        v = next(s for s in info["streams"] if s["codec_type"] == "video")
        a = next((s for s in info["streams"] if s["codec_type"] == "audio"), None)
        findings, directives = [], []
        if v.get("codec_name") != "h264" or (v["width"], v["height"]) != (OUT_W, OUT_H):
            findings.append(f"video stream {v.get('codec_name')} {v['width']}x{v['height']}")
        if not a or a.get("codec_name") != "aac":
            findings.append("audio stream missing/not aac")
        vol = sh(["ffmpeg", "-v", "info", "-i", str(video), "-af", "volumedetect", "-vn", "-f", "null", "-"], check=False).stderr.decode(errors="replace")
        m = re.search(r"mean_volume:\s*(-?[\d.]+) dB", vol)
        if m and float(m.group(1)) < -45:
            findings.append("audio effectively silent")
        fdir = work / "qa_frames"
        shutil.rmtree(fdir, ignore_errors=True)
        fdir.mkdir()
        sh(["ffmpeg", "-y", "-v", "error", "-i", str(video), "-vf", "select='gt(scene,0.28)',scale=512:-2", "-vsync", "vfr", "-frames:v", "60",
            str(fdir / "f_%03d.jpg")], check=False)
        frames = sorted(fdir.glob("f_*.jpg"))
        if len(frames) < 6:
            sh(["ffmpeg", "-y", "-v", "error", "-i", str(video), "-vf", "fps=0.3,scale=512:-2", "-frames:v", "24", str(fdir / "u_%03d.jpg")], check=False)
            frames = sorted(fdir.glob("*.jpg"))
        kept, prev = [], None
        for p in frames:
            small = np.asarray(Image.open(p).convert("RGB").resize((16, 16)), dtype=np.float32)
            if prev is None or np.abs(small - prev).mean() > 4.0:
                kept.append(p)
                prev = small
            if len(kept) >= 24:
                break
        parts: list[dict] = []
        for p in kept[:24]:
            parts.append({"inline_data": {"mime_type": "image/jpeg", "data": base64.b64encode(p.read_bytes()).decode()}})
        parts.append({"text": self.PROMPT + "\nYou are seeing scene-aware frames extracted from the video (not the video itself) plus the transcript:\n" + transcript[:3000]})
        try:
            res = AuditResult.model_validate(extract_json(self.gem.generate(parts, temperature=0.2)))
        except Exception as e:  # noqa: BLE001
            log.error("Local-frame Gemini review failed too: %s", str(e)[:200])
            res = AuditResult(score=75, findings=["vision review unavailable"])
        res.findings = findings + res.findings
        if findings:
            res.score = min(res.score, 70)
        return res


# ----------------------------------------------------------------------------------------------
# rea-video quality gate
# ----------------------------------------------------------------------------------------------
class ReaVideoQualityGate:
    def __init__(self, fontsize: int = 68, margin_v: int = 390):
        self.fontsize, self.margin_v = fontsize, margin_v

    def measure(self, video: Path, plan: Plan, tl: Timeline, caps: list[dict], sfx_placed: list[dict], bpm: int, work: Path) -> dict:
        from PIL import Image  # noqa: PLC0415
        rep: dict[str, Any] = {"hard_fail": [], "notes": []}
        info = ffprobe(video)
        dur = float(info["format"]["duration"])
        v = next(s for s in info["streams"] if s["codec_type"] == "video")
        a = next((s for s in info["streams"] if s["codec_type"] == "audio"), None)
        if not a:
            rep["hard_fail"].append("missing audio stream")
        if not (60 <= dur <= 115):
            rep["hard_fail"].append(f"duration {dur:.1f}s outside 60-115s")
        rep["duration"] = dur
        # 1. visual layer
        sh(["ffmpeg", "-y", "-v", "error", "-i", str(video), "-vf", "fps=2,scale=96:-2,format=gray", "-f", "rawvideo", str(work / "qa_gray.raw")])
        raw = np.fromfile(work / "qa_gray.raw", dtype=np.uint8)
        h2 = int(v["height"] * 96 / v["width"]) // 2 * 2
        n = raw.size // (96 * h2)
        fr = raw[: n * 96 * h2].reshape(n, h2, 96).astype(np.float32)
        f0 = fr[0]
        if f0.mean() <= 12 or f0.std() <= 15:
            rep["hard_fail"].append("black/blank frame 0")
        diffs = np.abs(np.diff(fr, axis=0)).mean(axis=(1, 2)) if n > 1 else np.array([9.0])
        static_run, worst = 0, 0
        for d in diffs:
            static_run = static_run + 1 if d < 0.25 else 0
            worst = max(worst, static_run)
        rep["longest_static_sec"] = worst / 2
        vis = 100.0 - max(0.0, (worst / 2 - 4.0)) * 15
        # 2. narrative
        beats = {s.beat for s in plan.shots}
        narr = 100.0 * len(beats & set(BEATS)) / len(BEATS)
        # 3. packaging
        maxw = max((c["words"] for c in caps), default=0)
        top_pct = (OUT_H - self.margin_v - self.fontsize * 2.4) / OUT_H * 100
        bot_pct = (OUT_H - self.margin_v) / OUT_H * 100
        pack = 100.0
        if maxw > 4:
            pack -= 40
            rep["hard_fail"].append("caption exceeds 4 words")
        if top_pct < 68 or bot_pct > 82:
            pack -= 30
            rep["hard_fail"].append(f"caption box {top_pct:.0f}%-{bot_pct:.0f}% leaves safe zone")
        rep["caption_box_pct"] = (round(top_pct), round(bot_pct))
        rep["caption_contrast"] = "15.4:1 (#FFD84D on #000)"
        # 4. audio
        vol = sh(["ffmpeg", "-v", "info", "-i", str(video), "-af", "ebur128=peak=true", "-vn", "-f", "null", "-"], check=False).stderr.decode(errors="replace")
        mI = re.findall(r"I:\s+(-?[\d.]+) LUFS", vol)
        mP = re.findall(r"Peak:\s+(-?[\d.]+) dBFS", vol)
        lufs = float(mI[-1]) if mI else -99.0
        peak = float(mP[-1]) if mP else 0.0
        rep["lufs"], rep["peak_db"] = lufs, peak
        aud = 100.0
        if not (-17 <= lufs <= -11):
            aud -= 25
        if peak > -0.5:
            aud -= 25
            rep["notes"].append("clipping risk")
        major = [s for s in plan.shots if s.impact or s.camera_move.name in ("whip_pan_transition", "dolly_zoom_vertigo") or s.sfx]
        anchored = sum(1 for s in major if any(abs(p["t"] - (s.start_sec + float(e.get("at_offset", 0)))) <= 0.12 for p in sfx_placed if p["shot"] == s.id
                                               for e in (s.sfx or [{"at_offset": 0.0}])))
        ratio = anchored / len(major) if major else 1.0
        rep["sfx_anchor_ratio"] = round(ratio, 2)
        if ratio < 0.6:
            aud -= 15
        # 5. rhythm
        thirds = len(plan.shots)
        durs = [s.end_sec - s.start_sec for s in plan.shots]
        setup = [d for s, d in zip(plan.shots, durs) if s.beat in ("context", "twist_setup")]
        clim = [d for s, d in zip(plan.shots, durs) if s.beat in ("escalation", "climax_reversal")]
        rhythm = 100.0
        if setup and clim and (sum(clim) / len(clim)) >= (sum(setup) / len(setup)):
            rhythm -= 30
            rep["notes"].append("climax shots not tighter than setup")
        beat = 60.0 / bpm
        offs = [min((s.start_sec % beat), beat - (s.start_sec % beat)) for s in plan.shots[1:]]
        on_beat = sum(1 for o in offs if o <= 0.18) / max(1, len(offs))
        rep["cut_on_beat"] = round(on_beat, 2)
        if on_beat < 0.4:
            rhythm -= 15
        rep["shots"] = thirds
        rep["scores"] = {"visual": max(0, vis), "narrative": narr, "packaging": max(0, pack), "audio": max(0, aud), "rhythm": max(0, rhythm)}
        return rep

    def composite(self, rep: dict, watch: Optional[AuditResult]) -> float:
        w = {"visual": 25, "narrative": 15, "packaging": 15, "audio": 20, "rhythm": 10}
        tot = sum(rep["scores"][k] * v for k, v in w.items())
        wt = sum(w.values())
        if watch is not None:
            tot += watch.score * 15
            wt += 15
        return round(tot / wt, 1)


# ----------------------------------------------------------------------------------------------
# SEO + release summary
# ----------------------------------------------------------------------------------------------
class SeoPackageBuilder:
    def __init__(self, gem: GoogleAIStudioClient):
        self.gem = gem

    def build(self, script: ScriptPackage, tl: Timeline) -> SeoPackage:
        narr = " ".join(s["text"] for s in tl.spans)[:1800]
        prompt = f"""Write YouTube Shorts metadata for this animated history/folklore Short. Script:\n{narr}\nContext note: {script.context_note}
Return JSON {{"title":"5-9 words, paradox/emotional contrast, ends with ONE emoji from 🤔 😨 😱 😮 🤦‍♂️ 🎖️, total under 60 chars","ab_titles":["paradox","stakes","twist"],
"description_hook":"2 punchy sentences, no spoiler of the ending twist","source_note":"1 sentence grounding the real event/folklore origin",
"cta_question":"specific debate-sparking question tied to the moral dilemma","hashtags":["#shorts","#history","#animation","#truestory","#storytime","+2 topic tags"],
"tags":["25-35 tags mixing: animated history shorts, true historical stories, zelva style animation, 2.5d cartoon shorts, viral moral stories + story-specific"],
"pinned_comment":"sharp polarising 1-sentence question"}}. All tags together must total 450-500 characters max."""
        try:
            seo: SeoPackage = self.gem.generate_json(prompt, SeoPackage, temperature=0.8)
        except PipelineError:
            seo = SeoPackage(title=script.title[:52] + " 🤔", ab_titles=[script.title] * 3, description_hook=script.context_note,
                             hashtags=["#shorts", "#history", "#animation", "#truestory", "#storytime"], tags=["animated history shorts", "true historical stories"])
        if len(seo.title) > 60:
            seo.title = seo.title[:57].rstrip() + "…"
        acc, tags = 0, []
        for t in seo.tags:
            if acc + len(t) + 2 > 490:
                break
            tags.append(t)
            acc += len(t) + 2
        seo.tags = tags
        return seo


# ----------------------------------------------------------------------------------------------
# Orchestration
# ----------------------------------------------------------------------------------------------
@dataclass
class VideoResult:
    index: int
    path: Path
    script: ScriptPackage
    seo: SeoPackage
    duration: float
    shots: int
    score: float
    status: str
    candidate: Candidate
    watch_engine: str


class Factory:
    def __init__(self, cfg: Config):
        self.cfg = cfg
        self.gem = GoogleAIStudioClient(cfg)
        self.cf = CloudflareWorkersAIClient(cfg)
        self.hist = GitHubHistoryClient(cfg).fetch_previous_release_topics()
        self.niche = ZelvaNicheEngine(self.gem, self.cf, self.hist)
        self.audio = AudioAndMasteringEngine(self.cf, self.gem)
        self.director = ShotDirectorPlanner(self.gem)
        self.stage = ThreeJSStageBuilder()
        self.watch = VideoWatchAuditor(self.gem)
        self.seo = SeoPackageBuilder(self.gem)

    def produce(self, idx: int, seed: dict, taken_titles: list[str]) -> VideoResult:
        log.info("===== VIDEO %d | pillar %s | %s | %s | %s | %s =====", idx, seed["pillar"], seed["era"], seed["region"], seed["twist"], seed["role"])
        work = Path(tempfile.mkdtemp(prefix=f"zelva_v{idx}_"))
        try:
            cand = self.niche.pick_topic(seed, taken_titles, self.cfg.custom_topics[idx - 1] if idx - 1 < len(self.cfg.custom_topics) else "")
            script = self.niche.write_script(cand, seed)
            log.info("Script: %s | %d words | bpm %d | palette %s", script.title, sum(len(l.text.split()) for l in script.lines),
                     script.bpm, PALETTES[script.color_palette_id]["name"])
            tl = self.audio.build_timeline(script)
            tail = 1.3
            clocks = self.director.clocks(script, tl, tail)
            log.info("Clocks: story=%s screen=%.1fs total=%.1fs beat=%.3fs", clocks["story_time"], tl.duration, clocks["total"], clocks["beat_sec"])
            plan = self.director.plan(script, tl, clocks, cand.title)
            plate_files = make_plates(self.cf, plan, script, work)
            total = clocks["total"]
            tension = self.tension_curve(plan, total)
            sfx_track, placed = self.audio.build_sfx_track(plan.shots, total)
            bgm = self.audio.build_bgm(total, script.bpm, tension, script.triumphant_ending)
            self.stage.build(work, plan, script, tl, total, plate_files, self.cfg.render_w, self.cfg.render_h)
            frames = int(round(total * FPS))
            harness = PlaywrightRenderHarness(work)
            silent = work / "silent.mp4"
            try:
                harness.render(frames, silent)
            except RenderError as e:
                log.error("Render failed (%s) -> automatic safe-mode repair render", str(e)[:300])
                harness.render(frames, silent, safe=True)
            out_name = f"video_{idx}_{slugify(script.title)}.mp4"
            out_path = work / out_name
            fs, mv = 68, 390
            caps = self.audio.build_ass(tl.words, script, plan.shots, work / "captions.ass", fontsize=fs, margin_v=mv)
            self.audio.master(work, silent, tl.voice, sfx_track, bgm, "captions.ass", out_path)
            status = "qa-skipped"
            score, engine = 0.0, "none"
            if not self.cfg.skip_qa:
                gate = ReaVideoQualityGate(fs, mv)
                transcript = "\n".join(f"[{s['start']:.1f}] {s['speaker']}: {s['text']}" for s in tl.spans)
                for attempt in range(2):
                    rep = gate.measure(out_path, plan, tl, caps, placed, script.bpm, work)
                    watch, engine = self.watch.audit(out_path, transcript, work)
                    score = gate.composite(rep, watch)
                    log.info("QA attempt %d: score %.1f hard_fail=%s watch=%s(%s) findings=%s", attempt + 1, score, rep["hard_fail"], watch.score,
                             engine, watch.findings[:4])
                    if score >= 80 and not rep["hard_fail"]:
                        status = "verified"
                        break
                    if attempt == 0:
                        log.warning("Quality gate failed; running ONE targeted repair cycle")
                        directives = " ".join(rep["hard_fail"] + watch.repair_directives).lower()
                        fs2 = 60 if "caption" in directives else fs
                        mv2 = 400 if "caption" in directives else mv
                        gate = ReaVideoQualityGate(fs2, mv2)
                        caps = self.audio.build_ass(tl.words, script, plan.shots, work / "captions.ass", fontsize=fs2, margin_v=mv2)
                        if any(k in directives for k in ("black", "blank", "frame 0", "webgl", "render", "texture")):
                            harness.render(frames, silent, safe=True)
                        self.audio.master(work, silent, tl.voice, sfx_track, bgm, "captions.ass", out_path, duck_ratio=8, bgm_gain=0.28)
                    else:
                        status = "needs-review"
            seo = self.seo.build(script, tl)
            final = self.cfg.output_dir / out_name
            shutil.copy2(out_path, final)
            return VideoResult(idx, final, script, seo, media_duration(final), len(plan.shots), score, status, cand, engine)
        finally:
            shutil.rmtree(work, ignore_errors=True)

    @staticmethod
    def tension_curve(plan: Plan, total: float) -> list[tuple[float, float]]:
        pts = [(0.0, 0.45)]
        held = next((s for s in plan.shots if s.held), None)
        for s in plan.shots:
            lvl = {"hook": 0.5, "context": 0.35, "twist_setup": 0.55, "escalation": 0.8, "climax_reversal": 0.95, "payoff": 0.7, "resolution": 0.4}[s.beat]
            pts.append((s.start_sec, lvl))
        if held:
            pts = [p for p in pts if not (held.start_sec - 0.3 < p[0] < held.end_sec + 0.05)]
            pts += [(held.start_sec, 0.05), (held.end_sec - 0.05, 0.05), (held.end_sec + 0.3, 1.0)]
        pts.append((total, 0.2))
        pts.sort()
        return pts


def write_outputs(cfg: Config, results: list[VideoResult]) -> None:
    out = cfg.output_dir
    seo_lines, rel = [], [f"# Zelva Daily Shorts — {time.strftime('%Y-%m-%d', time.gmtime())}", ""]
    for r in results:
        s = r.seo
        seo_lines += [
            "=" * 72, f"VIDEO {r.index}: {r.path.name}", "=" * 72, "",
            "PRIMARY TITLE (Zelva Curiosity-Gap Formula):", s.title, "",
            "A/B TEST TITLE VARIANTS:", *[f"  {i + 1}. {t}" for i, t in enumerate(s.ab_titles[:3])], "",
            "RETENTION-ENGINEERED DESCRIPTION:", s.description_hook, s.source_note, s.cta_question, " ".join(s.hashtags[:7]), "",
            "SEO TAGS:", ", ".join(s.tags), "",
            "PINNED COMMENT:", s.pinned_comment, "",
            "PRODUCTION & QA TELEMETRY:",
            f"  duration {r.duration:.1f}s | shots {r.shots} | BPM {r.script.bpm} | palette {PALETTES[r.script.color_palette_id]['name']}",
            f"  composite QA score {r.score} | status {r.status} | watch engine {r.watch_engine}", ""]
        rel += [f"## Video {r.index}", f"TITLE: {s.title}", f"FIGURES: {'; '.join(r.script.figures)}", f"ERA: {r.script.era}",
                f"PREMISE: {r.candidate.premise[:300]}", f"HOOK: {r.script.lines[0].text}", f"QA: {r.score} ({r.status})", ""]
    (out / "seo.txt").write_text("\n".join(seo_lines), encoding="utf-8")
    (out / "release_summary.md").write_text("\n".join(rel), encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=2)
    ap.add_argument("--output-dir", default="./dist")
    ap.add_argument("--skip-qa", action="store_true")
    args = ap.parse_args()
    try:
        cfg = Config.load(args)
    except PipelineError as e:
        log.error("%s", e)
        return 2
    cfg.output_dir.mkdir(parents=True, exist_ok=True)
    if not shutil.which("ffmpeg"):
        log.error("ffmpeg not found on PATH")
        return 2
    fac = Factory(cfg)
    seeds = fac.niche.roll_random_topic_seeds(max(2, cfg.count))
    results: list[VideoResult] = []
    taken: list[str] = []
    for i in range(1, cfg.count + 1):
        seed = seeds[i - 1]
        for attempt in range(2):
            try:
                r = fac.produce(i, seed, taken)
                results.append(r)
                taken.append(r.seo.title)
                break
            except Exception as e:  # noqa: BLE001
                log.exception("Video %d attempt %d failed: %s", i, attempt + 1, e)
                seed = fac.niche.roll_random_topic_seeds(2)[0]  # fresh random tuple on retry
    if results:
        write_outputs(cfg, results)
    log.info("Done: %d/%d videos produced.", len(results), cfg.count)
    return 0 if len(results) == cfg.count else 1


if __name__ == "__main__":
    sys.exit(main())
