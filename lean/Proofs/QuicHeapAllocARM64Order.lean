import Proofs.QuicHeapAllocARM64Effect
import Proofs.QuicHeapAllocReference

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered

def pcAt (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4*i)

theorem pc_plus (base : Word) (i j : Nat) :
    pcAt base i + BitVec.ofNat 64 (4*j) = pcAt base (i+j) := by
  unfold pcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem one {base : Word} {s t : State} (i : Fin words.length)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base i.val) (eval : run base i.val s = t) :
    Steps base [observe base i.val s] s t := by
  apply nextAt i img live pc _ (.nil t)
  simpa only [run, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt), Option.getD_some]
    using eval

theorem one_run {base : Word} {s : State} (i : Fin words.length)
    (img : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base i.val) :
    Steps base [observe base i.val s] s (run base i.val s) :=
  one i img live pc rfl

theorem putReg_same (s : State) (r : BitVec 5) (v : Word) (r31 : r ≠ 31#5) :
    reg (putReg s r v) r = v := by
  simp [putReg, reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, r31]

theorem putReg_other (s : State) (r q : BitVec 5) (v : Word) (different : q ≠ r) :
    reg (putReg s r v) q = reg s q := by
  by_cases q31 : q = 31#5
  · rw [q31]
    rfl
  · by_cases r31 : r = 31#5 <;>
      simp [putReg, reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, q31, r31, different]

def orderStop (s : State) (base : Word) : State :=
  (s.setPState (compareFlags (reg s 10) (reg s 1))).setPC (pcAt base 13)

def orderStep (s : State) (base : Word) : State :=
  (putReg (putReg (s.setPState (compareFlags (reg s 10) (reg s 1))) 10
    (reg s 10 + reg s 10)) 9 (reg s 9 + 1)).setPC (pcAt base 8)

def plain (base : Word) (site : Nat) : Event := ⟨pcAt base site, 4, none⟩

theorem order_stop_steps (base : Word) (s : State)
    (img : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 8)
    (enough : (reg s 1).toNat ≤ (reg s 10).toNat) :
    Steps base [plain base 8, plain base 9] s (orderStop s base) := by
  let t := (s.setPState (compareFlags (reg s 10) (reg s 1))).advancePC
  have lead := one (base := base) ⟨8, by decide⟩ img live pc (effect8 base s)
  have pc' : t.pc = pcAt base 9 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 8 1
  have tail := one (base := base) (s := t) (t := orderStop s base)
    ⟨9, by decide⟩ img live pc' (by
      rw [effect9, branchCS _ (reg s 10) (reg s 1) _ rfl, if_pos enough, pc']
      change t.setPC (pcAt base 9 + 16) = _
      rw [show pcAt base 9 + (16 : Word) = pcAt base 13 from pc_plus base 9 4]
      rfl)
  exact steps_append lead tail

theorem order_next_steps (base : Word) (s : State)
    (img : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 8)
    (short : (reg s 10).toNat < (reg s 1).toNat) :
    Steps base [plain base 8, plain base 9, plain base 10, plain base 11, plain base 12]
      s (orderStep s base) := by
  let u := (s.setPState (compareFlags (reg s 10) (reg s 1))).advancePC
  let v := u.advancePC
  let w := (putReg v 10 (reg s 10 + reg s 10)).advancePC
  let x := (putReg w 9 (reg s 9 + 1)).advancePC
  have lead := one (base := base) ⟨8, by decide⟩ img live pc (effect8 base s)
  have uPC : u.pc = pcAt base 9 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 8 1
  have vPC : v.pc = pcAt base 10 := by
    change u.pc + 4#64 = _
    rw [uPC]
    exact pc_plus base 9 1
  have wPC : w.pc = pcAt base 11 := by
    change v.pc + 4#64 = _
    rw [vPC]
    exact pc_plus base 10 1
  have xPC : x.pc = pcAt base 12 := by
    change w.pc + 4#64 = _
    rw [wPC]
    exact pc_plus base 11 1
  have justBranch : run base 9 u = v := by
    rw [effect9, branchCS _ (reg s 10) (reg s 1) _ rfl, if_neg (Nat.not_le_of_gt short)]
  have justDouble : run base 10 v = w := effect10 base v
  have justOrder : run base 11 w = x := by
    have h : reg w 9 = reg s 9 := putReg_other v 10 9 _ (by decide)
    rw [effect11, h]
  have jump : run base 12 x = orderStep s base := by
    rw [effect12, xPC]
    have pcEq : pcAt base 12 + (-16 : Word) = pcAt base 8 := by
      rw [← pc_plus base 8 4, BitVec.add_assoc]
      simp
    rw [pcEq]
    rfl
  exact steps_append lead <| steps_append (one (s := u) ⟨9, by decide⟩ img live uPC justBranch) <|
    steps_append (one (s := v) ⟨10, by decide⟩ img live vPC justDouble) <|
      steps_append (one (s := w) ⟨11, by decide⟩ img live wPC justOrder)
        (one (s := x) ⟨12, by decide⟩ img live xPC jump)

def orderTrace (base : Word) (count : Nat) : List Event :=
  (List.replicate count [plain base 8, plain base 9, plain base 10, plain base 11,
    plain base 12]).flatten ++ [plain base 8, plain base 9]

def ControlFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    (∀ r : BitVec 5, r ≠ 9 → r ≠ 10 → reg t r = reg s r) ∧
    t.regs.read 31 = s.regs.read 31

theorem order_find (base : Word) (s : State) (start want : Nat)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base 8) (ord : reg s 9 = BitVec.ofNat 64 start)
    (size : reg s 10 = BitVec.ofNat 64 (blockBytes start))
    (lo : start ≤ want) (hi : want < 64)
    (enough : (reg s 1).toNat ≤ blockBytes want)
    (small : ∀ j, start ≤ j → j < want → blockBytes j < (reg s 1).toNat) :
    ∃ t, Steps base (orderTrace base (want - start)) s t ∧ ControlFrame s t ∧
      t.pc = pcAt base 13 ∧ reg t 9 = BitVec.ofNat 64 want ∧
      reg t 10 = BitVec.ofNat 64 (blockBytes want) := by
  induction distance : want - start generalizing s start with
  | zero =>
    have eq : start = want := by omega
    subst start
    have sizeFits : blockBytes want < 2^64 := by have h := block_max hi; omega
    have large : (reg s 1).toNat ≤ (reg s 10).toNat := by
      rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sizeFits]
      exact enough
    exact ⟨orderStop s base, order_stop_steps base s img live pc large,
      ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl, rfl⟩, rfl, ord, size⟩
  | succ n ih =>
    have lt : start < want := by omega
    have sizeFits : blockBytes start < 2^64 := by
      have h := block_max (show start < 64 by omega)
      omega
    have short : (reg s 10).toNat < (reg s 1).toNat := by
      rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sizeFits]
      exact small start (by omega) lt
    let u := orderStep s base
    have other (r : BitVec 5) (h9 : r ≠ 9) (h10 : r ≠ 10) : reg u r = reg s r := by
      change reg (putReg (putReg (s.setPState _) 10 _) 9 _) r = _
      rw [putReg_other _ _ _ _ h9, putReg_other _ _ _ _ h10]
      rfl
    have u9 : reg u 9 = BitVec.ofNat 64 (start+1) := by
      change reg (putReg _ 9 _) 9 = _
      rw [putReg_same _ _ _ (by decide), ord, BitVec.ofNat_add]
      rfl
    have u10 : reg u 10 = BitVec.ofNat 64 (blockBytes (start+1)) := by
      change reg (putReg (putReg (s.setPState _) 10 _) 9 _) 10 = _
      rw [putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide), size,
        block_double, Nat.mul_two, BitVec.ofNat_add]
    have u1 := other 1 (by decide) (by decide)
    obtain ⟨t, tail, frame, tPC, t9, t10⟩ := ih u (start+1) img live rfl u9 u10
      (by omega) (by rw [u1]; exact enough)
      (fun j ge below => by rw [u1]; exact small j (by omega) below) (by omega)
    have lead := order_next_steps base s img live pc short
    have runBoth := steps_append lead tail
    have traceEq : orderTrace base (want-start) =
        [plain base 8, plain base 9, plain base 10, plain base 11, plain base 12] ++
          orderTrace base (want-(start+1)) := by
      unfold orderTrace
      rw [show want-start = (want-(start+1))+1 by omega, List.replicate_succ,
        List.flatten_cons, List.append_assoc]
    rw [distance, show want-(start+1) = n by omega] at traceEq
    rw [traceEq]
    refine ⟨t, runBoth, ⟨frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.1, ?_, frame.2.2.2.2.2⟩, tPC, t9, t10⟩
    intro r r9 r10
    exact (frame.2.2.2.2.1 r r9 r10).trans (other r r9 r10)

end Quic.HeapAlloc.ARM64
