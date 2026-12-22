import Proofs.QuicSendVNRISCV64Protect
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.Put24.Contract (Load)
open Quic.Action.Registered (address expectedReads expectedWrites)
open Quic.Action.RISCV64 (image)
variable {l : Load .linuxRV} {i j : Nat}

theorem noAlias (e : Entry p base s perm) (h : (a,8) ∈ expectedWrites (keyAt p base s))
    (out : ¬ (Quic.Baseline.Region.mk a 8).Contains b) (hj : j < 8) :
    p.physical b ≠ address (p.physical a) j := by
  intro eq
  have ok := actionWrite e h
  have hit := e.unique _ b (writeScoped p ok hj) ((e.contiguous a _ ok _ hj).trans eq.symm)
  apply out
  have bound : a.toNat+8 ≤ 2^64 := by
    rcases actionSpot e h with rfl | ⟨i,_,hi,_,rfl⟩
    · have := stackNat e
      have lo := e.lower
      unfold slot offset
      rw [offset_nat _ _ (by omega)]
      omega
    · have := e.geometry.queue.bound
      rw [offset,offset_nat _ _ (by omega)]
      omega
  exact hit ▸ Quic.Action.Registered.addressIn (r:=⟨a,8⟩) bound hj

theorem grant (e : Entry p base s perm) (h : Prepared p base s t)
    (pc : l.actualEntry = actionPC base) (call : l.actualCall = base+64)
    (identity : l.linkedEntry = Quic.Action.Registered.linkedEntry .linuxRV ∧
      l.linkedCall ∈ Quic.Action.Registered.linkedCalls .linuxRV) :
    Quic.Action.RISCV64.Entry l (launch p base s t) := by
  have key := atKey e h pc call
  have used := e.geometry.used
  have len := h.listWord e (i:=0) (by omega)
  simp [offset] at len
  obtain ⟨status,mode,ms,mprv,user,trans⟩ := e.readProfile t h.full
  refine ⟨identity,by rw [key];exact contract e,by rw [pc];exact h.pc,
    by rw [targetPC call];exact h.link,?_,by rw [pc];exact actionAligned e,?_,?_,
    by rw [targetPC call];exact e.action.executable,?_,?_,
    (h.frame.1.registers .misa rfl).trans e.action.misa,
    (h.frame.1.registers .senvcfg rfl).trans e.action.senvcfg,
    (h.frame.1.registers .menvcfg rfl).trans e.action.menvcfg,
    ⟨status,ms,mprv⟩,user,⟨mode,trans⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · have eq : t.regs.get? .x2 = some (stack s) := h.sp
      simp only [launch,eq,Option.isSome_some]
    · have eq : t.regs.get? .x10 = some (data p s).actions := h.list
      simp only [launch,eq,Option.isSome_some]
    · have eq : t.regs.get? .x11 = some (stack s+128) := h.src
      simp only [launch,eq,Option.isSome_some]
    · have eq : t.regs.get? .x12 = some (stack s+144) := h.dst
      simp only [launch,eq,Option.isSome_some]
  · rw [key]
    change (stack s).toNat % 16 = 0
    rw [stackNat e];have := e.spAligned;have := e.lower;omega
  · rw [targetPC call]
    have := e.aligned
    rw [show (base+68).toNat = base.toNat+68 from offset_nat base 68 (by have := e.extent;omega)];omega
  · rw [key]
    exact congrArg BitVec.toNat len
  · rw [key]
    exact (h.listWord e (i:=8) (by omega)).trans e.geometry.queueOffset
  · rw [pc]
    exact e.action.fetch _ h.full
  · rw [key]
    exact e.action.read _ h.full
  · rw [key]
    exact e.action.store _ h.full
  · rw [pc]
    intro i hi
    rintro a ha ⟨j,hj,same⟩
    apply e.action.text i hi
    exact same ▸ writeScoped p (actionWrite e ha) hj
  · rw [key]
    intro a w ha ne j hj
    exact inputProtection e ha ne hj
  · rw [key]
    intro a ha j hj
    have cont := e.contiguous a _ (actionWrite e ha) j hj
    refine ⟨cont,fun keep => keep a ha ⟨j,hj,congrArg BitVec.toNat cont⟩⟩
  · rw [key]
    intro a ha b outside j hj
    exact noAlias e ha outside hj

#print axioms grant
end Quic.SendVN.RISCV64
