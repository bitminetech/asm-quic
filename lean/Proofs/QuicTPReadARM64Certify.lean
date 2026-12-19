import Proofs.QuicTPReadARM64First
import Proofs.QuicTPReadDecoderBinding
import Expected.QuicVgetARM64Baseline

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : Arm64.State} {k : ReadKind}

theorem childBase (e : Loaded l a) (k : ReadKind) :
    a.b.child .varint = (a.calls (decoderSite os k)).actualEntry := by
  have child := e.located.child (decoderSite os k)
  rw [show (callSite (decoderSite os k)).kind = .varint by cases os <;> cases k <;> rfl] at child
  exact child

def RegisteredEntry : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Quic.Vget.ARM64.LoadedEntry .linux
  | .macos => Quic.Vget.ARM64.LoadedEntry .macos
  | .windows => Quic.Vget.ARM64.LoadedEntry .windows

theorem Arrived.certify (h : Arrived a k origin s cur last wire)
    (e : Loaded l a) (z : DecoderGrant a) :
    RegisteredEntry os (a.calls (decoderSite os k)) s := by
  have core := h.entry e z
  rw [childBase e k] at core
  have ret : reg s 30 = Vget.Registered.returnPC (a.calls (decoderSite os k)) :=
    h.returning.trans (resumeAddress e k).symm
  have text : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (Framed.text e h.frame).linked
  have link : Vget.Registered.LinkedCall os.profile (a.calls (decoderSite os k))
      s.mem.read8 (Quic.Vget.ARM64.output s) := by
    rw [h.output]
    have same : decoderSite os k = leafCall os.profile k := by cases k <;> rfl
    rw [same]
    exact decoderBinding k e.geometry e.incoming.1 e.link e.located text
  cases os <;> exact ⟨core,link,ret⟩

end Quic.TPRead.ARM64
