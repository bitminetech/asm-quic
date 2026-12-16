import Proofs.RISCV64ResidentWord
import Proofs.QuicActionRISCV64Fetch

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

inductive Walk (target : Address) : List InstructionEvent → RAMMachine → RAMMachine → Prop where
  | done (s : RAMMachine) : Walk target [] s s
  | next {trace : List InstructionEvent} {s t next : RAMMachine} {event : InstructionEvent}
      {pc : Address} {w : Nat} {i : instruction}
      (atPC : s.regs.get? .PC = some pc) (inside : pc ≠ target)
      (decoded : fetchDecode.run s = .ok (some (w, i)) s)
      (observed : (observe pc w i).run s = .ok event s)
      (retired : (retireFetched executeInstruction).run s = .ok true next)
      (tail : Walk target trace next t) : Walk target (event :: trace) s t

variable {l : Load .linuxRV} {x : Guest} {s t u : RAMMachine} {es fs : List InstructionEvent}
  {target : Address}

theorem Walk.append (a : Walk target es s t) (b : Walk target fs t u) :
    Walk target (es ++ fs) s u := by
  induction a with
  | done => exact b
  | next pc inside dec obs ret _ ih => exact .next pc inside dec obs ret (ih b)

theorem Walk.finish (a : Walk target es s t) (atEnd : t.regs.get? .PC = some target) :
    Executes target es s t := by
  induction a with
  | done => exact .returned atEnd
  | next pc inside dec obs ret _ ih => exact .next pc inside dec obs ret (ih atEnd)

theorem Executes.unique (a : Executes target es s t) (b : Executes target fs s u) :
    es = fs ∧ t = u := by
  induction a generalizing fs u with
  | returned pc =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | next pc' inside => exact (inside (Option.some.inj (pc'.symm.trans pc))).elim
  | next pc inside dec obs ret _ ih =>
    cases b with
    | returned pc' => exact (inside (Option.some.inj (pc.symm.trans pc'))).elim
    | next pc' _ dec' obs' ret' tail =>
      cases Option.some.inj (pc.symm.trans pc')
      cases (dec.symm.trans dec')
      cases (obs.symm.trans obs')
      cases (ret.symm.trans ret')
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem single (h : Entry l x) (frame : ResidentFrame x.footprint x.machine s)
    (n : Nat) (hn : n ∈ offsets) (pc : s.regs.get? .PC = some (address l.actualEntry n))
    {e : InstructionEvent}
    (obs : (observe (address l.actualEntry n) (width n) (op n)).run s = .ok e s)
    (ret : (retireDecoded executeInstruction (width n) (op n)).run s = .ok true t) :
    Walk (continuation l) [e] s t := by
  have bound : n < 68 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have inside : address l.actualEntry n ≠ continuation l := by
    intro eq
    have mem : ((key l x).code image).Contains (address l.actualEntry n) :=
      addressIn h.geometry.codeValid bound
    rw [eq] at mem
    exact h.geometry.separateReturn mem
  obtain ⟨dec, retire⟩ := fetchRetire h frame n hn pc
  exact .next pc inside dec obs (retire.trans ret) (.done t)

theorem fetchWidth (h : Entry l x) (n : Nat) :
    (address l.actualEntry n).toNat % 4 = n % 4 := by
  have a := h.align
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem effects (h : Entry l x) (a v : Address) (grant : (a,8) ∈ expectedWrites (key l x))
    (valid : (Region.mk a 8).Valid) (m : RAMMachine) :
    (view x (patchWord m (x.physical a) v)).byteAt = writeWord (view x m).byteAt a v := by
  funext b
  by_cases inside : (Region.mk a 8).Contains b
  · obtain ⟨j,hj,rfl⟩ := inBounds valid inside
    unfold writeWord
    rw [insideOverwrite valid hj]
    change ((patchWord m (x.physical a) v).mem[(x.physical (address a j)).toNat]?).getD 0 = _
    rw [(h.storeLayout _ grant j hj).1, address, patchWord_byte _ _ _ _ hj]
    apply BitVec.eq_of_toNat_eq
    simp [byte, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  · unfold writeWord
    rw [outsideOverwrite inside]
    have apart := h.storeNoSynonym _ grant _ inside
    change ((patchWord m (x.physical a) v).mem[(x.physical b).toNat]?).getD 0 = _
    rw [patchWord_outside _ _ _ _ (fun i hi eq => apart i hi (BitVec.eq_of_toNat_eq eq))]
    rfl

end Quic.Action.RISCV64
