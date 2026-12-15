import Proofs.QuicStreamLostScratch
import Proofs.QuicStreamLostARM64Compose
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem packet0 (os : OS) : ScratchSlot os.profile 96 := by
  have p := packetSlot os.profile 0 (by decide) (by decide)
  cases os <;> exact p

theorem packet8 (os : OS) : ScratchSlot os.profile 104 := by
  have p := packetSlot os.profile 8 (by decide) (by decide)
  cases os <;> exact p

theorem packet16 (os : OS) : ScratchSlot os.profile 112 := by
  have p := packetSlot os.profile 16 (by decide) (by decide)
  cases os <;> exact p

variable {data : Bytes} {j : Nat}

def spill (c : Call os) (s : State) (j : Nat) (x : Address) :=
  {s with mem := s.mem.write64 (slot c.d.b os.profile j) x}

theorem spillSafe (c : Call os) (f : ScratchSlot os.profile j) :
    inside (frame c.d.b) (slot c.d.b os.profile j) 8 := by
  rw [← frameIs os];exact f.within c.d

theorem spillView (c : Call os) (s : State) (f : ScratchSlot os.profile j) (x : Address) :
    bytes (spill c s j x).mem = HistoryReserve.Registered.put (bytes s.mem) (slot c.d.b os.profile j) x.toNat :=
  putView s.mem _ _ (f.top c.d)

theorem spillRead (c : Call os) (s : State) (f : ScratchSlot os.profile j) (x : Address) :
    readLE (bytes (spill c s j x).mem) (slot c.d.b os.profile j).toNat 8 = x.toNat := by
  rw [spillView c s f]
  exact HistoryReserve.Registered.putRead x.isLt

theorem Ready.spilled (h : Ready c data s) (f : ScratchSlot os.profile j) (x : Address) :
    Ready c data (spill c s j x) := by
  have view : View c data 12 (spill c s j x) := by
    unfold View
    rw [spillView c s f]
    apply h.view.spill f.fit
    exact fun i hi => f.apart i (Nat.lt_of_lt_of_le hi h.view.bound)
  have frameOk : Frame c (spill c s j x) :=
    h.frame.extend (Quic.StreamDropRx.ARM64.MemoryFrame.word
      (allowed := (ARM64.frame c.d.b).Contains) s.mem (slot c.d.b os.profile j) x
      (fun _ hit => HeapAlloc.Registered.offset_in
        (by rw [← frameIs os];exact frameValid c.d) (spillSafe c f) hit))
      (fun _ hit => .inr hit)
  exact ⟨view,frameOk.permits,frameOk,h.live,h.sp,h.vectors,h.platform⟩

variable {x : Address} {i : Nat}

theorem addressAt (r : BitVec 5) (imm : BitVec 12) (h : At c data j s)
    (hj : j < words.length) (dec : instruction j = .addSubImm .W64 .ADD (.gpr r) .sp imm false)
    (off : imm.zeroExtend 64 = BitVec.ofNat 64 i)
    (keep : reg (set s r (slot c.d.b os.profile i)) 18 = reg s 18)
    (raw : (set s r (slot c.d.b os.profile i)).regs.read 31 = s.regs.read 31 := by rfl) :
    let t := (set s r (slot c.d.b os.profile i)).advancePC
    Route c s [cpu c.d.key j none] t ∧ At c data (j+1) t := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change (set s r (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
    rw [HeapAlloc.ARM64.addCarry,off,spIs h.1];rfl
  · change s.pc+4 = _
    rw [h.2,nextAddress]

theorem spillAt (r : BitVec 5) (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .str .X64 (.gpr r) (.Offset .sp (BitVec.ofNat 64 i)))
    (f : ScratchSlot os.profile i) (v : reg s r = x) :
    let t := (spill c s i x).advancePC
    Route c s [cpu c.d.key j (some (.write,Offset (fp c.d.b) i,8))] t ∧
      At c data (j+1) t := by
  have eq : slot c.d.b os.profile i = Offset (fp c.d.b) i := by
    unfold slot;rw [stackFrame];rfl
  have fit := spillSafe c f
  have ready := h.1.spilled f x
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ (.inr (eq ▸ fit)) ?_,
    ⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
  · change Event.caller s.pc (some (.write,s.sp + BitVec.ofNat 64 i,8)) = _
    rw [h.2,h.1.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [spOK h.1]
    change (if !(s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 8) then _
      else (s.setMem (s.mem.write64 (s.sp + BitVec.ofNat 64 i) (reg s r))).advancePC) = _
    have ok := h.1.permission.stackWrite _ _ fit
    unfold slot Offset at ok
    rw [spIs h.1,v,ok];rfl
  · change s.pc+4 = _
    rw [h.2,nextAddress]

end Quic.StreamLoss.ARM64
