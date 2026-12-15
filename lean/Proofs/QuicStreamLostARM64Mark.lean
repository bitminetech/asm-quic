import Proofs.QuicStreamLostARM64Reset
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

theorem zeroAt {data : Bytes} {j yes : Nat} (r : BitVec 5) (o : Address)
    (P : Prop) [Decidable P] (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .cbz .W64 false (.gpr r) o)
    (taken : address c.d.b.entry j + o = address c.d.b.entry yes)
    (eq : reg s r = 0 ↔ P) :
    let t := s.setPC (address c.d.b.entry (if P then yes else j+1))
    Route c s [cpu c.d.key j none] t ∧ At c data (if P then yes else j+1) t := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change (if reg s r == 0 then s.setPC (s.pc+o) else s.setPC (s.pc+4)) = _
    simp only [beq_iff_eq,eq,h.2,taken,nextAddress]
    split <;> rfl

theorem markBlock (h : At c c.d.m 16 s) (g : Inputs c s) (flags : reg s 9 = c.d.s.flags)
    (yes : c.d.key.retry = true) :
    ∃ t, At c c.d.marked 18 t ∧ Inputs c t ∧ Route c s (markEvents c.d.key) t := by
  let x := c.d.s.flags ||| 128
  let a := Offset c.d.b.state 48
  let b := (set s 9 x).advancePC
  have first : Route c s [cpu c.d.key 16 none] b := by
    refine tick (i := 16) (op := .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 128)
      (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [h.2];rfl
    · change (set s 9 (reg s 9 ||| 128)).advancePC = _
      rw [flags]
  have pc : b.pc = address c.d.b.entry 17 := by change s.pc+4 = _;rw [h.2,nextAddress]
  have pos : reg b 20 + 48 = a := by change reg s 20 + 48 = _;rw [g.state];rfl
  have scope : inside c.d.b.ram a 8 :=
    HeapAlloc.Registered.inside_offset c.d.valid.state (by decide : 48+8 ≤ 352) (by decide : 0 < 8)
  let t := (b.setMem (b.mem.write64 a x)).advancePC
  have second : Route c b [cpu c.d.key 17 (some (.write,a,8))] t := by
    have effect := storeWord c.d.b.entry b 20 9 48
      (h.1.permission.ramWrite _ _ (by rw [pos];exact scope))
    rw [pos] at effect
    refine tick (i := 17) (op := .str .X64 (.gpr 9) (.Offset (.gpr 20) 48))
      (by decide) pc h.1.live h.1.permission.caller (by decide +kernel) ?_ (.inl scope) effect
    change Event.caller b.pc (some (.write,reg b 20+48,8)) = _
    rw [pc,pos];rfl
  have frame : Frame c t := h.1.frame.extend (StreamDropRx.ARM64.MemoryFrame.word
    (allowed := c.d.b.ram.Contains) s.mem a x
    (fun _ hit => HeapAlloc.Registered.offset_in c.d.valid.state scope hit)) (fun _ hit => .inl hit)
  refine ⟨t,⟨⟨?_,frame.permits,frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩,
    ⟨g.state,g.first,g.stop,g.zero⟩,first.cons second⟩
  · change MemoryView _ _ _ _ (bytes (s.mem.write64 a x))
    rw [putView _ _ _ (Nat.le_trans scope.2 c.d.valid.state)]
    exact h.1.view.flags yes
  · change b.pc+4 = _;rw [pc,nextAddress]

end Quic.StreamLoss.ARM64
