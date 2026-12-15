import Proofs.QuicV3RISCV64Guard

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

open Sail.ConcurrencyInterfaceV1.PreSail

theorem rawByte (h : Kept c s) (rd : regidx) (loc : Address)
    (ok : canRead c.g loc 1) (src : s.regs.get? .x17 = some loc)
    (dst : (wX_bits rd (extend_value true ((mapping c.g s).byteAt loc))).run s = .ok () t) :
    (execute_LOAD 0 (.Regidx 17) rd true 1).run s = .ok (.Retire_Success ()) t := by
  have source : (rX_bits (.Regidx 17)).run s = .ok loc s := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x17 _ src]
  obtain ⟨ram,unm,_⟩ := c.grants.loads s h.st loc 1 ok
  obtain ⟨status,mode,stat,mp,trans⟩ := c.grants.translation s h.st
  have user := (c.grants.controls s h.st).2.2.2.1
  have read := registerWidth1Read (mapping := mapping c.g s) (.Regidx 17) source (off := 0)
    (by simpa using unm) status mode stat mp user trans (by simpa using ram) (Nat.mod_one _)
  have grant : (vmem_read (.Regidx 17) (sign_extend (m := 64) (0 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok ((mapping c.g s).byteAt loc)) s := by
    simpa using read
  have width : ((PreSail.assert (Int.toNat (1 : Int) ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind]
  erw [width]
  simp only [show Int.toNat (1 : Int) = 1 from rfl]
  erw [grant]
  change ((wX_bits _ (extend_value true ((mapping c.g s).byteAt loc))) >>= fun _ =>
    pure RETIRE_SUCCESS).run s = _
  rw [run_bind]
  rw [dst];rfl

def byteState (c : Call) (s : RAMMachine) (i pos : Nat) (r : Register) (v : RegisterType r) :=
  write c (write c s pos .x17 (c.g.d.a.byte i)) (pos+4) r v

abbrev inputByte (c : Call) (i : Nat) := (mapping c.g c.g.s).byteAt (c.g.d.a.byte i)

theorem headByte (h : Loop c s vs k i) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 12))
    (ok : i < c.g.d.a.stop) :
    let t := byteState c s i 16 .x13 ((inputByte c i).zeroExtend 64)
    Route c s [ev c.g.d.a 12,load c.g.d.a 16 (c.g.d.a.byte i) 1] t ∧
      Loop c t vs k i ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 20) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.byte i) 1 :=
    .inr ⟨rfl,i,h.low,ok,rfl⟩
  let u := write c s 16 .x17 (c.g.d.a.byte i)
  have one : Route c s [ev c.g.d.a 12] u ∧ Kept c u := by
    let q := phase c s 16
    have lhs : q.regs.get? .x10 = some c.g.d.a.packet := (read_put_other _ _ _ _ (by decide)).trans h.packet
    have rhs : q.regs.get? .x5 = some (num i) := (read_put_other _ _ _ _ (by decide)).trans h.pos
    have l : (rX_bits (.Regidx 10)).run q = .ok c.g.d.a.packet q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ lhs]
    have r : (rX_bits (.Regidx 5)).run q = .ok (num i) q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ rhs]
    refine quiet (i := 12) (j := 4) (fall := 16) (r := .x17)
      (op := .RTYPE (.Regidx 5,.Regidx 10,.Regidx 17,.ADD)) (by decide) rfl
      (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
    change (execute_RTYPE (.Regidx 5) (.Regidx 10) (.Regidx 17) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r];rfl
  let t := write c u 20 .x13 ((inputByte c i).zeroExtend 64)
  have two : Route c u [load c.g.d.a 16 (c.g.d.a.byte i) 1] t ∧ Kept c t := by
    let z := phase c u 20
    have good := one.2.phaseAt 20
    have addr : u.regs.get? .x17 = some (c.g.d.a.byte i) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    refine ⟨tick (i := 16) (t := setReg z .x13 ((inputByte c i).zeroExtend 64)) 5
      (by decide) rfl (by decide) (read_put _ _ _) one.2.st 20 (by decide +kernel) _
      ?_ ?_ (fun _ _ bad => by cases bad) ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
      (good.set .x13 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
    · change (atByte c.g.d.a.entry 16,some ((u.regs.get? .x17).getD 0,1),none) = _
      rw [addr];rfl
    · intro v n eq
      change some (c.g.d.a.byte i,1) = some (v,n) at eq
      cases eq;exact scope
    · have hit := member c.g.d.packet (i := i) ok
      have kept := good.footprint _ (c.grants.code _ (by simp) _ hit)
      have eq : (mapping c.g z).byteAt (c.g.d.a.byte i) = inputByte c i :=
        congrArg (fun w => w.getD 0) kept.symm
      exact rawByte good (.Regidx 13) _ scope ((read_put_other _ _ _ _ (by decide)).trans addr)
        (by rw [eq];rfl)
  refine ⟨one.1.append two.1,⟨⟨two.2,h.written⟩,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,read_put _ _ _⟩
  all_goals simp (disch := decide) only [byteState,write,phase,setReg,read_put_other,
    h.packet,h.stop,h.output,h.left,h.pos]

theorem tailByte (h : Loop c s vs k i) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 50))
    (ok : i < c.g.d.a.stop) :
    let t := byteState c s i 54 .x17 ((inputByte c i).zeroExtend 64)
    Route c s [ev c.g.d.a 50,load c.g.d.a 54 (c.g.d.a.byte i) 1] t ∧
      Loop c t vs k i ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 58) := by
  have scope : CanRead .linuxRV c.g.d.a (c.g.d.a.byte i) 1 :=
    .inr ⟨rfl,i,h.low,ok,rfl⟩
  let u := write c s 54 .x17 (c.g.d.a.byte i)
  have one : Route c s [ev c.g.d.a 50] u ∧ Kept c u := by
    let q := phase c s 54
    have lhs : q.regs.get? .x10 = some c.g.d.a.packet := (read_put_other _ _ _ _ (by decide)).trans h.packet
    have rhs : q.regs.get? .x5 = some (num i) := (read_put_other _ _ _ _ (by decide)).trans h.pos
    have l : (rX_bits (.Regidx 10)).run q = .ok c.g.d.a.packet q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ lhs]
    have r : (rX_bits (.Regidx 5)).run q = .ok (num i) q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ rhs]
    refine quiet (i := 50) (j := 15) (fall := 54) (r := .x17)
      (op := .RTYPE (.Regidx 5,.Regidx 10,.Regidx 17,.ADD)) (by decide) rfl
      (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
    change (execute_RTYPE (.Regidx 5) (.Regidx 10) (.Regidx 17) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r];rfl
  let t := write c u 58 .x17 ((inputByte c i).zeroExtend 64)
  have two : Route c u [load c.g.d.a 54 (c.g.d.a.byte i) 1] t ∧ Kept c t := by
    let z := phase c u 58
    have good := one.2.phaseAt 58
    have addr : u.regs.get? .x17 = some (c.g.d.a.byte i) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    refine ⟨tick (i := 54) (t := setReg z .x17 ((inputByte c i).zeroExtend 64)) 16
      (by decide) rfl (by decide) (read_put _ _ _) one.2.st 58 (by decide +kernel) _
      ?_ ?_ (fun _ _ bad => by cases bad) ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
      (good.set .x17 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
    · change (atByte c.g.d.a.entry 54,some ((u.regs.get? .x17).getD 0,1),none) = _
      rw [addr];rfl
    · intro v n eq
      change some (c.g.d.a.byte i,1) = some (v,n) at eq
      cases eq;exact scope
    · have hit := member c.g.d.packet (i := i) ok
      have kept := good.footprint _ (c.grants.code _ (by simp) _ hit)
      have eq : (mapping c.g z).byteAt (c.g.d.a.byte i) = inputByte c i :=
        congrArg (fun w => w.getD 0) kept.symm
      exact rawByte good (.Regidx 17) _ scope ((read_put_other _ _ _ _ (by decide)).trans addr)
        (by rw [eq];rfl)
  refine ⟨one.1.append two.1,⟨⟨two.2,h.written⟩,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,read_put _ _ _⟩
  all_goals simp (disch := decide) only [byteState,write,phase,setReg,read_put_other,
    h.packet,h.stop,h.output,h.left,h.pos]

end Quic.V3.RVBody
