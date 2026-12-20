import Proofs.QuicAlpnLibp2pRISCV64Setup
import Proofs.QuicAlpnLibp2pBaseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

structure Done (l : Load .linuxRV) (s : State) (m : RAMMachine) (t : State) (v : Word) : Prop where
  status : reg t.cpu .x10 = 0
  returnPC : t.cpu.regs.get? .PC = some (callReturn l)
  frame : Frame s t
  kept : RetainsRegs s.cpu t.cpu
  memory : t.cpu.mem = (patchWord m (s.physical (key l s).output) v).mem

theorem finishes {l : Load .linuxRV} {s : State} (h : Loaded l s) (c : Cursor l s 142) (v : Word)
    (out : G.a2.get c.cpu = (key l s).output) (value : G.a7.get c.cpu = v) :
    ∃ t, Steps l.actualEntry (callReturn l) c.state (store (key l s)) t ∧ Done l s c.cpu t v := by
  let p := key l s
  let pa := s.physical p.output
  have ptr : loadAddress c.cpu .a2 0 = p.output := by
    change G.a2.get c.cpu + 0 = _
    simpa using out
  have hs := Cursor.store c h (by decide +kernel) 4 0 .a2 (some .a7) ptr
    (by rw [ptr]; exact h.geometry.outputAligned) rfl
  change Prefix c (c.storeStage 4 pa (G.a7.get c.cpu) _) _ at hs
  rw [value] at hs
  let c146 := c.storeStage 4 pa v (fun j hj => (h.storeLayout j hj).2)
  have storePath : Prefix c c146 [event p 45 none (some (p.output, 8))] := by
    simpa [c146, observe, event, site, offsets, widths,
      show reg c.cpu .x12 = G.a2.get c.cpu from regG .a2 _, out] using hs
  let c148 := c146.writeStage 2 .a0 0
  have zeroPath : Prefix c146 c148 [event p 46] :=
    Cursor.imm c146 h (by decide +kernel) 2 .add 0 none .a0 rfl
  have ⟨suffix, frame⟩ := returnStep h c148.frame c148.pc
  let q := put (put (put c148.cpu .nextPC (address l.actualEntry 150)) .nextPC (callReturn l)) .PC (callReturn l)
  have eq0 : reg q .x10 = 0 := by
    rw [show reg q .x10 = G.a0.get q from regG .a0 _]
    simp [q, G.getPC, G.getNextPC, c148]
  refine ⟨{s with cpu := q}, (storePath.trans zeroPath).steps suffix, eq0, read_put _ _ _,
    ⟨frame.1, c148.nonreg, rfl⟩, (((c148.kept.set _ _).set _ _).set _ _), rfl⟩

theorem rejects {l : Load .linuxRV} {s : State} (h : Loaded l s) (c : Cursor l s 140)
    (out : G.a2.get c.cpu = (key l s).output) :
    ∃ t, Steps l.actualEntry (callReturn l) c.state (reject (key l s)) t ∧ Done l s c.cpu t 0 := by
  let c142 := c.writeStage 2 .a7 0
  have pref : Prefix c c142 [event (key l s) 44] :=
    Cursor.imm c h (by decide +kernel) 2 .add 0 none .a7 rfl
  obtain ⟨t, suffix, facts⟩ := finishes h c142 0 (by simpa [c142] using out)
    (Cursor.getWriteSelf _ _ _ _)
  exact ⟨t, pref.steps suffix, facts.status, facts.returnPC, facts.frame, facts.kept, facts.memory⟩

theorem deterministic {base ret : Word} {s t u : State} {events other : List Access}
    (one : Steps base ret s events t) (two : Steps base ret s other u) :
    t = u ∧ events = other := by
  induction one generalizing u other with
  | returned s atRet =>
    cases two with
    | returned => exact ⟨rfl, rfl⟩
    | step _ pc away => exact False.elim (away (Option.some.inj (pc.symm.trans atRet)))
  | @step s t off n i live events index pc away fetched retired remaining ih =>
    cases two with
    | returned _ atRet => exact False.elim (away (Option.some.inj (pc.symm.trans atRet)))
    | @step _ _ off' n' i' live' events' index' pc' away' fetched' retired' tail =>
      have addr := Option.some.inj (pc.symm.trans pc')
      have bounds : ∀ j ∈ offsets, j < 152 := by decide +kernel
      have offEq : off = off' := by
        have bv : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := by
          unfold address at addr
          bv_omega
        have nat := congrArg BitVec.toNat bv
        change off % 2^64 = off' % 2^64 at nat
        rw [Nat.mod_eq_of_lt (by have := bounds off index; omega),
          Nat.mod_eq_of_lt (by have := bounds off' index'; omega)] at nat
        exact nat
      subst off'
      have decoded := fetched.symm.trans fetched'
      have retiredEq := retired.symm.trans retired'
      cases decoded
      cases retiredEq
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem patchWordMem {a b : RAMMachine} (mem : a.mem = b.mem) (p v : Word) :
    (patchWord a p v).mem = (patchWord b p v).mem := by
  have fold (is : List Nat) (a b : RAMMachine) (eq : a.mem = b.mem) :
      (is.foldl (fun q i => patchRAM q (address p i) ((v >>> (8 * i)).setWidth 8)) a).mem =
      (is.foldl (fun q i => patchRAM q (address p i) ((v >>> (8 * i)).setWidth 8)) b).mem := by
    induction is generalizing a b with
    | nil => exact eq
    | cons i is ih => exact ih _ _ (by simp [patchRAM, eq])
  exact fold (List.range 8) a b mem

theorem patchResult {l : Load .linuxRV} {s t : State} (h : Loaded l s) (v : Word)
    (frame : Frame s t) (hm : t.cpu.mem = (patchWord s.cpu (s.physical (key l s).output) v).mem) :
    read t (key l s).output = v ∧
      (∀ a, ¬ (region (key l s).output 8).Contains a →
        (view t t.cpu).byteAt a = (view s s.cpu).byteAt a) ∧
      t.executable = s.executable ∧ t.readable = s.readable ∧ t.physical = s.physical := by
  have phys := congrArg State.physical frame.2.2
  have permX := congrArg State.executable frame.2.2
  have permR := congrArg State.readable frame.2.2
  let p := key l s
  let r := patchWord s.cpu (s.physical p.output) v
  have each (i : Nat) (hi : i < 8) :
      (view t t.cpu).byteAt (address p.output i) = (v >>> (8 * i)).setWidth 8 := by
    change (t.cpu.mem[(t.physical (address p.output i)).toNat]?).getD 0 = _
    rw [hm, show t.physical = s.physical from phys, (h.storeLayout i hi).1]
    have byte := patchWord_byte s.cpu (s.physical p.output) v i hi
    have normalized : (patchWord s.cpu (s.physical p.output) v).mem[(address (s.physical p.output) i).toNat]? =
        some ((v >>> (8 * i)).setWidth 8) := byte
    change (patchWord s.cpu (s.physical p.output) v).mem[(address (s.physical p.output) i).toNat]?.getD 0 = _
    rw [normalized]
    rfl
  refine ⟨?_, ?_, permX, permR, phys⟩
  · change mappedBytes (view t t.cpu) p.output 8 = v
    simp only [mappedBytes]
    rw [show p.output + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = address p.output 7 by unfold address; bv_omega]
    rw [show p.output + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = address p.output 6 by unfold address; bv_omega]
    rw [show p.output + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = address p.output 5 by unfold address; bv_omega]
    rw [show p.output + 1#64 + 1#64 + 1#64 + 1#64 = address p.output 4 by unfold address; bv_omega]
    rw [show p.output + 1#64 + 1#64 + 1#64 = address p.output 3 by unfold address; bv_omega]
    rw [show p.output + 1#64 + 1#64 = address p.output 2 by unfold address; bv_omega]
    rw [show p.output + 1#64 = address p.output 1 by unfold address; bv_omega]
    have first := each 0 (by decide)
    rw [addressZero] at first
    rw [each 7 (by decide), each 6 (by decide), each 5 (by decide), each 4 (by decide), each 3 (by decide), each 2 (by decide), each 1 (by decide), first]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    repeat' split
    all_goals
      simp (disch := omega) only [decide_eq_true, Bool.true_and, Nat.reduceMul, Nat.reduceAdd]
      congr 1
      omega
  · intro a outside
    change (t.cpu.mem[(t.physical a).toNat]?).getD 0 = _
    rw [hm, show t.physical = s.physical from phys]
    have notIndex (j : Nat) (hj : j < 8) : (s.physical a).toNat ≠ (address (s.physical p.output) j).toNat := by
      intro eq
      exact h.storeNoSynonym a outside j hj (BitVec.eq_of_toNat_eq eq)
    rw [patchWord_outside _ _ _ _ notIndex]
    rfl

end Quic.AlpnLibp2p.RISCV64
