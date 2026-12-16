import Proofs.QuicWinsockARM64Control

namespace Quic.Winsock.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {k : Service} {p : Key} {s t u : State} {es : List Event}


theorem fdValue (e : Loaded .reset l p s) (fr : Frame .reset p s.mem t.mem) :
    t.mem.read64 p.input = s.mem.read64 p.input := by
  have g := e.geometry.arguments rfl
  exact MemoryFrame.read64 fr _ (fun _ hi => g.2.2.2.2.2 _ (offset_in g.1
    (show inside p.inSlot p.input 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi))

theorem resetReady (e : Loaded .reset l p s) : Native .reset p (resetEntry s) := by
  have g := e.geometry
  have fr := resetMemory e
  have sp : (resetEntry s).sp = p.frame .arm .reset := resetSp e
  refine ⟨e.live,sp,by rw [sp];exact alignedFrame g,?_,congrArg (· + 16) (resetSp e),
    rfl,rfl,rfl,congrArg (· + 20) (resetSp e),rfl,?_,?_,?_,?_⟩
  · change s.pc+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4 = p.entry+64
    rw [e.pc];bv_omega
  · rw [resetData e];exact (stackReads _ _ _).1
  · exact fr.readable _ _ (e.stackRead _ _ (by simpa [plus] using g.room 0 8 (by decide) (by decide)))
  · exact fr.readable _ _ (e.stackRead _ _ (g.room 16 4 (by decide) (by decide)))
  · rw [MemoryFrame.writeable fr]
    exact e.stackWrite _ _ (g.room 20 4 (by decide) (by decide))

theorem resetArgs (e : Loaded .reset l p s) :
    args .reset (resetEntry s) = request .reset (s.mem.read64 p.input) := by
  have fd : reg (resetEntry s) 0 = s.mem.read64 p.input := by
    change (startup0 s).mem.read64 (reg s 0) = _
    rw [(e.inputs rfl).1];exact fdValue (t := startup0 s) e (pushed e)
  have inp : (resetEntry s).mem.read32 (reg (resetEntry s) 2) = 0 := by
    rw [(resetReady e).2.2.2.2.1,resetData e];exact (stackReads _ _ _).2.2
  unfold args request
  rw [fd,inp]
  change Request.control _ _ _ = Request.control _ _ _
  congr 1
  change ((12#64 &&& 65535) ||| 0x98000000).setWidth 32 = 0x9800000c
  decide +kernel

theorem resetSpilled (e : Loaded .reset l p s) :
    (resetEntry s).mem.read64 (p.sp-16) = reg s 29 ∧
    (resetEntry s).mem.read64 (p.sp-16+8) = p.ret := by
  let f := p.frame .arm .reset
  have fp : p.sp-16 = plus f 32 := by change p.sp-16 = p.sp-48+32;bv_omega
  have lr : p.sp-16+8 = plus f 40 := by change p.sp-16+8 = p.sp-48+40;bv_omega
  rw [resetData e,lr,fp,stackAbove _ _ _ _ (by decide) (by decide),
      stackAbove _ _ _ _ (by decide) (by decide),← fp,← lr]
  exact spilled e

theorem resetOutPtr (e : Loaded .reset l p s) {c : BitVec 32} {v : State}
    (reply : Reply .reset p (resetEntry s) c v) : v.mem.read64 (v.sp+8) = p.output := by
  have g := e.geometry
  rw [reply.sp,(resetReady e).2.1]
  refine (MemoryFrame.read64 (replyArea reply) _ ?_).trans ?_
  · intro i hi
    have low := g.low
    have fn := g.frame_nat
    change (p.frame .arm .reset).toNat = p.sp.toNat-48 at fn
    change 48 + _ + _ ≤ _ at low
    have valid : (Region.mk (p.frame .arm .reset) 48).Valid := by
      change (p.frame .arm .reset).toNat+48 ≤ 2^64
      omega
    have num := offset_nat valid (d := 8+i) (w := 1) (by change 8+i+1 ≤ 48;omega) (by decide)
    simp only [BitVec.ofNat_add,← BitVec.add_assoc] at num
    unfold area
    change (p.frame .arm .reset+8+BitVec.ofNat 64 i).toNat = (p.frame .arm .reset).toNat+(8+i) at num
    intro h
    obtain ⟨_,h⟩ := h
    simp only at h
    omega
  · rw [resetData e];exact (stackReads _ _ _).2.1

end Quic.Winsock.ARM64
