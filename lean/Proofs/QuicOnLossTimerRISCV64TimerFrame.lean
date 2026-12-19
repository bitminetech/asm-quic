import Proofs.QuicOnLossTimerRISCV64TimerChild
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerRISCV64TimerEnv
import Expected.QuicOnLossTimerRISCV64TimerRun

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a k s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

theorem bytes_address (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (mappedRead a.physical s v) := by
  rw [bytes,mappedBytesView,if_pos (BitVec.isLt _),BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem byte_grant (e : Loaded l a) {v} (hit : timerWrite .linuxRV a.b v) :
    canWrite a.b v 1 := by
  refine ⟨.inl rfl,Nat.mod_one _,?_⟩
  rcases hit with a|b
  · exact .inl ⟨a.1,a.2⟩
  · exact .inr ⟨b.1.1,b.1.2⟩

theorem child_unique (e : Loaded l a) {v q} (hit : timerWrite .linuxRV a.b v)
    (eq : a.physical v = a.physical q) : v = q := by
  have z := e.writeInjective v q 1 (byte_grant e hit) 0 (by decide)
  rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at z
  exact z eq

theorem child_protected (e : Loaded l a) {v} (hit : timerWrite .linuxRV a.b v) :
    ¬ a.footprint (a.physical v).toNat := by
  have z := e.writesApart v 1 (byte_grant e hit) 0 (by decide)
  rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at z
  exact z

open Quic.SetLossTimer.RFC9002.RISCV64 (ByteAddress temporary)

theorem timer_footprint (h : TimerStart a k s) (e : Loaded l a) (u : TimerPlacement a.calls k) {i : Nat}
    (kept : ∀ v, timerWrite .linuxRV a.b v → i ≠ (a.physical v).toNat) :
    ¬ ((timerCall h e u).privateBytes i ∨ ∃ j < 8, i = ByteAddress (timerCall h e u).out j) := by
  rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩)
  · exact kept _ (.inr (timer_stack_address e hj)) eq
  · apply kept _ (.inl (offset_in e.geometry.state e.geometry.timerWord hj))
    change i = (a.physical (a.b.connection + lossTimerOffset + BitVec.ofNat 64 j)).toNat
    rw [e.writeLinear _ _ (timer_writable e) j hj]
    exact eq

theorem TimerResult.frame (r : TimerResult h e u m es t) :
    ∀ v : Address, ¬ timerWrite .linuxRV a.b v → bytes a t v.toNat = bytes a s v.toNat := by
  intro v free
  have out := timer_footprint h e u (i := (a.physical v).toNat) fun w scope eq =>
    free ((child_unique e scope (BitVec.eq_of_toNat_eq eq.symm)) ▸ scope)
  have eq : t.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? := r.output.2.2.1.outside _ out
  rw [bytes_address,bytes_address]
  unfold mappedRead
  rw [eq]

theorem TimerResult.fixed (r : TimerResult h e u m es t) : CallFrame a t := by
  have fr := r.output.2.2.1
  refine ⟨fun z hz => (h.writes.1.regs z hz).trans (r.abi.2.1 z ?_).symm,?_,fun i hi => fr.retains i (h.writes.1.retains i hi),h.writes.1.present.transport ?_⟩
  · intro used
    apply hz
    simp only [temporary,List.mem_cons,List.not_mem_nil,or_false] at used
    unfold duringCall volatileReg
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ScratchRegister]
  · intro i phi
    have out := timer_footprint h e u (i := i) fun v scope eq =>
      child_protected e scope (eq ▸ phi)
    exact (h.writes.1.ram i phi).trans (fr.outside _ out).symm


  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact (r.abi.2.2 1).symm
    · exact (r.abi.2.2 2).symm
    · exact (r.abi.2.2 3).symm

end Quic.OnLossTimer.RISCV64
