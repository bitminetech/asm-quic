import Proofs.QuicStreamLostScratch
import Proofs.QuicStreamLostX86_64Compose
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem packet0 (os : OS) : ScratchSlot os.profile 40 := by
  have p := packetSlot os.profile 0 (by decide) (by decide)
  cases os <;> exact p

theorem packet8 (os : OS) : ScratchSlot os.profile 48 := by
  have p := packetSlot os.profile 8 (by decide) (by decide)
  cases os <;> exact p

theorem packet16 (os : OS) : ScratchSlot os.profile 56 := by
  have p := packetSlot os.profile 16 (by decide) (by decide)
  cases os <;> exact p

variable {data : Bytes} {j : Nat}

def spill (c : Call os) (s : Cpu) (j : Nat) (x : Address) :=
  {s with mem := s.mem.writeSize .q (slot c.d.b os.profile j) x}

theorem spillSafe (c : Call os) (f : ScratchSlot os.profile j) :
    inside (frame c.d.b) (slot c.d.b os.profile j) 8 := by
  rw [← frameIs os];exact f.within c.d

theorem spillView (c : Call os) (s : Cpu) (f : ScratchSlot os.profile j) (x : Address) :
    bytes (spill c s j x).mem = HistoryReserve.Registered.put (bytes s.mem) (slot c.d.b os.profile j) x.toNat :=
  putView s.mem _ _ (f.top c.d)

theorem spillRead (c : Call os) (s : Cpu) (f : ScratchSlot os.profile j) (x : Address) :
    readLE (bytes (spill c s j x).mem) (slot c.d.b os.profile j).toNat 8 = x.toNat := by
  rw [spillView c s f]
  exact HistoryReserve.Registered.putRead x.isLt

theorem Ready.spilled (h : Ready c data s) (f : ScratchSlot os.profile j) (x : Address) :
    Ready c data (spill c s j x) := by
  have view : View c data 6 (spill c s j x) := by
    unfold View
    rw [spillView c s f]
    apply h.view.spill f.fit
    exact fun i hi => f.apart i (Nat.lt_of_lt_of_le hi h.view.bound)
  exact ⟨view,view.images,view.outside,h.live,h.sp,h.ambient⟩

variable {x : Val}

theorem addressAt (r : GPR) (i : Nat) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.lea .q r {base := some .rsp,disp := BitVec.ofNat 64 i},5⟩)
    (keep : (s.regs.set r (Offset (fp c.d.b) i)).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r (Offset (fp c.d.b) i), rip := Offset c.d.b.entry (j+5)}
    Route c s [cpu c.d.key j 5 none none] t ∧ At c data (j+5) t := by
  subst j
  have inc : s.rip + 5#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+5) := by rw [h.2];exact offPlus _ _ 5
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,5,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Value.trunc,Size.mask,
      Ea.addr,Ea.offset,Regs.get,h.1.sp,mask,inc]
    try rfl

theorem spillAt (r : GPR) (i : Nat) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.mov .q (.mem {base := some .rsp,disp := BitVec.ofNat 64 i}) (.reg r),5⟩)
    (f : ScratchSlot os.profile (8+i)) (val : s.regs.get r = x) :
    let t := {spill c s (8+i) x with rip := Offset c.d.b.entry (j+5)}
    Route c s [cpu c.d.key j 5 none (some (Offset (frame c.d.b).base (8+i),8))] t ∧ At c data (j+5) t := by
  subst j
  have inc : s.rip + 5#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+5) := by rw [h.2];exact offPlus _ _ 5
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  have eq : slot c.d.b os.profile (8+i) = Offset (frame c.d.b).base (8+i) := by
    unfold slot;rw [stackFrame];rfl
  have adj : Offset (frame c.d.b).base (8+i) = Offset (fp c.d.b) i := by
    simp only [Offset,frame,fp,BitVec.ofNat_add];bv_omega
  have safe := spillSafe c f
  rw [eq] at safe
  have ready := h.1.spilled f x
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  · rw [adj]
    simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨(fun _ z => by cases z),(fun _ z => by cases z;exact Or.inr safe)⟩
  · have step := storeWord s r .rsp (BitVec.ofNat 64 i) 5 h.1.live
    rw [show s.regs.get .rsp = _ from h.1.sp,val,inc] at step
    unfold spill
    rw [eq,adj]
    exact step

end Quic.StreamLoss.X86_64
