import Proofs.QuicLookupRISCV64Invoke
import Proofs.QuicLookupBorrow
import Proofs.QuicLookupRISCV64Decode
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region)
open Quic.HeapFree.RISCV64 (mappedRead)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {k : TableKind} {c : Call k} {s t : RAMMachine}

theorem byteEq (c : Call k) (h : stable c.g s) {r : Region}
    (hr : r ∈ [c.g.d.b.code .linuxRV k,c.g.d.b.callee .linuxRV,c.g.d.b.ram,c.g.d.b.input])
    {x : Address} (hx : r.Contains x) :
    (mapping c.g s).byteAt x = (mapping c.g c.g.s).byteAt x := by
  simp only [mapping,mappedRead,h.2 _ (c.grants.code r hr _ hx)]

theorem viewEq (m n : LinuxMapping) (v : Address) (w : Nat)
    (h : ∀ i < w, m.byteAt (atByte v i) = n.byteAt (atByte v i)) :
    mappedBytes m v w = mappedBytes n v w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    have x := h 0 (by omega)
    simp [atByte] at x
    have next : mappedBytes m (v+1) w = mappedBytes n (v+1) w := by
      apply ih
      intro i hi
      rw [show atByte (v+1) i = atByte v (i+1) by unfold atByte;rw [BitVec.ofNat_add];bv_omega]
      exact h (i+1) (by omega)
    cases w with
    | zero => exact x
    | succ w => simp only [mappedBytes,x]; exact congrArg (fun y => y ++ n.byteAt v) next

theorem equalWord (c : Call k) (h : stable c.g s) {v : Address}
    (hv : Within ⟨v,8⟩ c.g.d.b.ram) :
    mappedBytes (mapping c.g s) v 8 = mappedBytes (mapping c.g c.g.s) v 8 :=
  viewEq _ _ _ _ (fun i hi => byteEq c h (r := c.g.d.b.ram) (by simp) (hv.sub (member hv.1 hi)))

theorem viewAgrees (c : Call k) (st : stable c.g s)
    (word : mappedBytes (mapping c.g s) c.g.d.b.low 8 = c.g.d.v.stride) :
    Agrees c.g.d.v (Slot.RISCV64.values (invocation c.g s)) := by
  have a : c.g.d.v.table = (Slot.RISCV64.values (invocation c.g s)).table :=
    ((equalWord c st c.g.d.tableWord.1).trans c.grants.table).symm
  have b : c.g.d.v.count = (Slot.RISCV64.values (invocation c.g s)).count :=
    ((equalWord c st c.g.d.countWord.1).trans c.grants.count).symm
  have g : c.g.d.v.stride = (Slot.RISCV64.values (invocation c.g s)).stride := by
    change _ = mappedBytes (mapping c.g s) (c.g.d.b.stride .linuxRV) 8
    rw [show c.g.d.b.stride .linuxRV = c.g.d.b.low by
      change c.g.d.b.low+0+0 = _;simp,word]
  have h : c.g.d.v.handle = (Slot.RISCV64.values (invocation c.g s)).handle := by
    refine c.grants.handle.symm.trans (Eq.symm ?_)
    apply viewEq (mapping c.g s) _ c.g.d.b.handle 8
    exact fun i hi => byteEq c st (r := c.g.d.b.input) (by simp) (member c.g.d.valid.handle hi)
  have eq (yes : c.g.d.v.valid) :
      c.g.d.v.header c.g.d.v.offset =
        (Slot.RISCV64.values (invocation c.g s)).header (Slot.RISCV64.values (invocation c.g s)).offset := by
    have off : c.g.d.v.offset = (Slot.RISCV64.values (invocation c.g s)).offset := by
      unfold Inputs.offset
      rw [a,g,h]
    rw [← off,c.grants.headers]
    have fit := (candidateWithin c.g.d yes).1
    have rd (j : Nat) (hj : j+4 ≤ 8) :
        mappedBytes (mapping c.g s) (atByte (c.g.d.b.state+c.g.d.v.offset) j) 4 =
          mappedBytes (mapping c.g c.g.s) (atByte (c.g.d.b.state+c.g.d.v.offset) j) 4 := by
      apply viewEq
      intro i hi
      unfold atByte
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact byteEq c st (r := c.g.d.b.ram) (by simp) (fit.sub (member (i := j + i) fit.1 (by change j + i < 8;omega)))
    change _ = Slot.RISCV64.project (mapping c.g s) (args c.g) c.g.d.v.offset
    unfold Slot.RISCV64.project
    congr 1
    · simpa [atByte,args] using (rd 0 (by decide)).symm
    · exact (rd 4 (by decide)).symm
  exact ⟨a,b,g,h,fun v => congrArg Slot.Header.generation (eq v),
    fun v _ => congrArg Slot.Header.inUse (eq v)⟩

end Quic.Lookup.RVBody
