import Proofs.QuicTPReadX86First
import Proofs.QuicTPReadDecoderBinding
import Expected.QuicVgetX86_64Baseline

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : Cpu} {k : ReadKind}

theorem childBase (e : Loaded l a) (k : ReadKind) :
    a.b.child .varint = (a.calls (decoderSite os k)).actualEntry := by
  have child := e.located.child (decoderSite os k)
  rw [show (callSite (decoderSite os k)).kind = .varint by cases os <;> cases k <;> rfl] at child
  exact child

def RegisteredEntry : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Quic.Vget.X86_64.LoadedEntry .linux
  | .macos => Quic.Vget.X86_64.LoadedEntry .macos
  | .windows => Quic.Vget.X86_64.LoadedEntry .windows

theorem Arrived.certify (h : Arrived a k origin s cur last wire)
    (e : Loaded l a) (z : DecoderGrant a) (df : origin.flags.df = false) :
    RegisteredEntry os (a.calls (decoderSite os k)) s := by
  have core := h.entry e z df
  rw [childBase e k] at core
  have ret : s.mem.readSize .q s.regs.rsp = Vget.Registered.returnPC (a.calls (decoderSite os k)) :=
    h.returning.trans (resumeAddress e k).symm
  have text : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [eq]
    exact (Framed.text e h.frame).wrapper
  have link : Vget.Registered.LinkedCall os.profile (a.calls (decoderSite os k))
      s.mem.read (Quic.Vget.X86_64.output s) := by
    rw [h.output]
    have same : decoderSite os k = leafCall os.profile k := by cases k <;> rfl
    rw [same]
    exact decoderBinding k e.geometry e.incoming.1 e.link e.located text
  cases os <;> exact ⟨core,link,ret⟩

end Quic.TPRead.X86_64
