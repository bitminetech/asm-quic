import Proofs.QuicConnFindODCIDRVMemory

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}
theorem jump (s : RAMMachine) (pc next : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc+sign_extend (m := 64) imm)) := by
  have edge := permit_jump s _ aligned compressed
  have zeroWrite (q : RAMMachine) : (wX_bits (r 0) next).run q = .ok () q := rfl
  simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ atPC,
    show (get_next_pc ()).run s = .ok next s from run_read _ .nextPC _ atNext, edge, zeroWrite]

private theorem branchLT (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BLTU).run s =
      .ok (.Retire_Success ()) (if lhs.toNat < rhs.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]


private theorem branchEQ (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BEQ).run s =
      .ok (.Retire_Success ()) (if lhs = rhs then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs = rhs <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]


private theorem branchNE (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BNE).run s =
      .ok (.Retire_Success ()) (if lhs ≠ rhs then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs ≠ rhs <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, ne_eq, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]



def Same (s t : RAMMachine) : Prop :=
  s.mem = t.mem ∧ ∀ reg, reg ≠ .PC → reg ≠ .nextPC → s.regs.get? reg = t.regs.get? reg

theorem transfer {dest : Nat} {c : Prop} [Decidable c] {op : instruction}
    (h : Ready e off s) (bound : off < (image .linuxRV).length)
    (decode : fetchOpcode.run s = .ok (some op) s) (events : observe s op = [])
    (ex : (executeSite op).run (stage l s off) = .ok (.Retire_Success ())
      (if c then put (stage l s off) .nextPC (site l dest) else stage l s off)) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(off,4)] []) t ∧
      Ready e (if c then dest else off+4) t ∧ Same s t := by
  by_cases take : c
  · rw [if_pos take] at ex ⊢
    refine ⟨_,one h bound decode events ex (read_put _ _ _),⟨frame_trans (stageFrame h)
      (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
        (frame_put _ _ _ _ (by simp [ScratchRegister]))),read_put _ _ _⟩,rfl,?_⟩
    intro q pc npc
    simp only [stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ npc]
  · rw [if_neg take] at ex ⊢
    refine ⟨_,one h bound decode events ex (read_put _ _ _),⟨frame_trans (stageFrame h)
      (frame_put _ _ _ _ (by simp [ScratchRegister])),read_put _ _ _⟩,rfl,?_⟩
    intro q pc npc
    simp only [stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ npc]

theorem pcStage (h : Ready e off s) :
    (stage l s off).regs.get? .PC = some (site l off) :=
  (read_put_other _ _ _ _ (by decide)).trans h.pc

theorem zcaStage (h : Ready e off s) :
    (currentlyEnabled .Ext_Zca).run (stage l s off) = .ok true (stage l s off) :=
  zca_of_frame (stageFrame h) e.misa

theorem edge8 (h : Ready e 8 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(8,4)] []) t ∧
      Ready e (if a.toNat < b.toNat then 200 else 12) t ∧ Same s t := by
  have target : site l 8 + sign_extend (m := 64) (192 : BitVec 13) = site l 200 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 8 + sign_extend (m := 64) (192 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 200 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchLT (stage l s 8) _ 192 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 8) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a.toNat < b.toNat) (dest := 200) h (by decide) (ins8 h) rfl ex

theorem edge20 (h : Ready e 20 s) {a : Word} (left : s.regs.get? .x6 = some a) {b : Word} (right : s.regs.get? .x14 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(20,4)] []) t ∧
      Ready e (if a.toNat < b.toNat then 208 else 24) t ∧ Same s t := by
  have target : site l 20 + sign_extend (m := 64) (188 : BitVec 13) = site l 208 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 20 + sign_extend (m := 64) (188 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 208 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchLT (stage l s 20) _ 188 (r 6) (r 14) a b (pcStage h)
    (read6 (s := stage l s _) ((read_put_other _ .nextPC .x6 _ (by decide)).trans left)) (read14 (s := stage l s 20) ((read_put_other _ .nextPC .x14 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a.toNat < b.toNat) (dest := 208) h (by decide) (ins20 h) rfl ex

theorem edge48 (h : Ready e 48 s) {a : Word} (left : s.regs.get? .x16 = some a) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(48,4)] []) t ∧
      Ready e (if a = 0 then 208 else 52) t ∧ Same s t := by
  have target : site l 48 + sign_extend (m := 64) (160 : BitVec 13) = site l 208 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 48 + sign_extend (m := 64) (160 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 208 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchEQ (stage l s 48) _ 160 (r 16) (r 0) a 0 (pcStage h)
    (read16 (s := stage l s _) ((read_put_other _ .nextPC .x16 _ (by decide)).trans left)) (show (rX_bits (r 0)).run (stage l s 48) = .ok 0 (stage l s 48) from rfl) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a = 0) (dest := 208) h (by decide) (ins48 h) rfl ex

theorem edge56 (h : Ready e 56 s) {a : Word} (left : s.regs.get? .x5 = some a) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(56,4)] []) t ∧
      Ready e (if a = 0 then 188 else 60) t ∧ Same s t := by
  have target : site l 56 + sign_extend (m := 64) (132 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 56 + sign_extend (m := 64) (132 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchEQ (stage l s 56) _ 132 (r 5) (r 0) a 0 (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (show (rX_bits (r 0)).run (stage l s 56) = .ok 0 (stage l s 56) from rfl) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a = 0) (dest := 188) h (by decide) (ins56 h) rfl ex

theorem edge64 (h : Ready e 64 s) {a : Word} (left : s.regs.get? .x5 = some a) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(64,4)] []) t ∧
      Ready e (if a = 0 then 188 else 68) t ∧ Same s t := by
  have target : site l 64 + sign_extend (m := 64) (124 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 64 + sign_extend (m := 64) (124 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchEQ (stage l s 64) _ 124 (r 5) (r 0) a 0 (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (show (rX_bits (r 0)).run (stage l s 64) = .ok 0 (stage l s 64) from rfl) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a = 0) (dest := 188) h (by decide) (ins64 h) rfl ex

theorem edge76 (h : Ready e 76 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(76,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 80) t ∧ Same s t := by
  have target : site l 76 + sign_extend (m := 64) (112 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 76 + sign_extend (m := 64) (112 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 76) _ 112 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 76) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins76 h) rfl ex

theorem edge84 (h : Ready e 84 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x11 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(84,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 88) t ∧ Same s t := by
  have target : site l 84 + sign_extend (m := 64) (104 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 84 + sign_extend (m := 64) (104 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 84) _ 104 (r 5) (r 11) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read11 (s := stage l s 84) ((read_put_other _ .nextPC .x11 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins84 h) rfl ex

theorem edge92 (h : Ready e 92 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x14 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(92,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 96) t ∧ Same s t := by
  have target : site l 92 + sign_extend (m := 64) (96 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 92 + sign_extend (m := 64) (96 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 92) _ 96 (r 5) (r 14) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read14 (s := stage l s 92) ((read_put_other _ .nextPC .x14 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins92 h) rfl ex

theorem edge104 (h : Ready e 104 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(104,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 108) t ∧ Same s t := by
  have target : site l 104 + sign_extend (m := 64) (84 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 104 + sign_extend (m := 64) (84 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 104) _ 84 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 104) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins104 h) rfl ex

theorem edge116 (h : Ready e 116 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(116,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 120) t ∧ Same s t := by
  have target : site l 116 + sign_extend (m := 64) (72 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 116 + sign_extend (m := 64) (72 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 116) _ 72 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 116) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins116 h) rfl ex

theorem edge128 (h : Ready e 128 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(128,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 132) t ∧ Same s t := by
  have target : site l 128 + sign_extend (m := 64) (60 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 128 + sign_extend (m := 64) (60 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 128) _ 60 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 128) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins128 h) rfl ex

theorem edge140 (h : Ready e 140 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(140,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 144) t ∧ Same s t := by
  have target : site l 140 + sign_extend (m := 64) (48 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 140 + sign_extend (m := 64) (48 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 140) _ 48 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 140) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins140 h) rfl ex

theorem edge152 (h : Ready e 152 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(152,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 156) t ∧ Same s t := by
  have target : site l 152 + sign_extend (m := 64) (36 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 152 + sign_extend (m := 64) (36 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 152) _ 36 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 152) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins152 h) rfl ex

theorem edge164 (h : Ready e 164 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(164,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 168) t ∧ Same s t := by
  have target : site l 164 + sign_extend (m := 64) (24 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 164 + sign_extend (m := 64) (24 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 164) _ 24 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 164) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins164 h) rfl ex

theorem edge176 (h : Ready e 176 s) {a : Word} (left : s.regs.get? .x5 = some a) {b : Word} (right : s.regs.get? .x6 = some b) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(176,4)] []) t ∧
      Ready e (if a ≠ b then 188 else 180) t ∧ Same s t := by
  have target : site l 176 + sign_extend (m := 64) (12 : BitVec 13) = site l 188 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 176 + sign_extend (m := 64) (12 : BitVec 13)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 188 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := branchNE (stage l s 176) _ 12 (r 5) (r 6) a b (pcStage h)
    (read5 (s := stage l s _) ((read_put_other _ .nextPC .x5 _ (by decide)).trans left)) (read6 (s := stage l s 176) ((read_put_other _ .nextPC .x6 _ (by decide)).trans right)) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := a ≠ b) (dest := 188) h (by decide) (ins176 h) rfl ex

theorem edge184 (h : Ready e 184 s) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(184,4)] []) t ∧
      Ready e 212 t ∧ Same s t := by
  have target : site l 184 + sign_extend (m := 64) (28 : BitVec 21) = site l 212 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 184 + sign_extend (m := 64) (28 : BitVec 21)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 212 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := jump (stage l s 184) _ (site l 188) 28 (pcStage h) (read_put _ _ _) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := True) (dest := 212) h (by decide) (ins184 h) rfl ex

theorem edge196 (h : Ready e 196 s) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(196,4)] []) t ∧
      Ready e 48 t ∧ Same s t := by
  have target : site l 196 + sign_extend (m := 64) (2097004 : BitVec 21) = site l 48 := by
    rw [site,site,BitVec.add_assoc]; rfl
  have align : Sail.BitVec.access (site l 196 + sign_extend (m := 64) (2097004 : BitVec 21)) 0 = 0#1 := by
    rw [target]
    have al := aligned e 48 (by decide)
    exact halfword_aligned_of_toNat _ (by omega)
  have ex := jump (stage l s 196) _ (site l 200) 2097004 (pcStage h) (read_put _ _ _) align (zcaStage h)
  rw [target] at ex
  exact transfer (c := True) (dest := 48) h (by decide) (ins196 h) rfl ex


end Quic.ConnFindODCID.RISCV64
