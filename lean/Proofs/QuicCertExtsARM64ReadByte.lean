import Proofs.QuicCertExtsARM64Byte

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



structure Fetched (a : Invocation os) (s : State) (off pos width stop n cursor : Nat)
    (prev : UInt8) (acc : Address) (v : UInt8) : Prop where
  folding : Folding a s off pos width stop n cursor prev acc
  octet : reg s 11 = v.toBitVec.setWidth 64

def fetchLog (b : Buffers) (cursor : Nat) : List Event :=
  [⟨b.entry + 272,4,[(.read,inputAt b cursor,1)]⟩]

theorem fetchScope (e : Loaded load a) {cursor : Nat} (fit : cursor < a.b.extent) :
    Scoped os.profile a.b (fetchLog a.b cursor) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b cursor,1) from .inr (.inl (g.windowRead fit))))) ?_
  exact Scoped.empty

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

theorem fetchByte (e : Loaded load a) (c : Folding a s 272 pos width stop n cursor prev acc)
    (sample : Sample a.b (original a) cursor v) :
    ∃ t, Runs a (fetchLog a.b cursor) s t ∧ bytes t.mem = bytes s.mem ∧
      Fetched a t 276 pos width stop n cursor prev acc v := by
  have b := c.measured.ready
  have h := b.active
  have p := h.atPC
  have ptr : reg s 19+reg s 9 = inputAt a.b cursor := by rw [b.base,c.index];rfl
  have read := Framed.read e p.frame _ _ (.inr (.inl (e.geometry.windowRead sample.fits)))
  let u69 := op38696a6b s
  have r68 := site68 e p (by rw [ptr];exact read)
  have p69 : At a u69 276 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r68
  simp only [observe,ptr] at run
  have live : Live a u69 276 := ⟨p69,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  refine ⟨u69,run,rfl,⟨⟨⟨live,c.measured.ready.base,c.measured.ready.pos,c.measured.ready.stop,c.measured.ready.table⟩,c.measured.limit,c.measured.first,c.measured.widthWord⟩,c.index,c.prior,c.packedWord⟩,?_⟩
  change (s.mem.read8 (reg s 19+reg s 9)).setWidth 64 = _
  rw [ptr,sourceByte e sample h.bank]

end Quic.CertExts.ARM64
