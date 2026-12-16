import Proofs.QuicAllocSlotRISCV64Memory

noncomputable section
namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

def address (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off

def stage (base : Address) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put s .nextPC (address base off + 4#64)

def regStep (base : Address) (off : Nat) (s : RAMMachine) (n : Nat) (v : Address) : RAMMachine :=
  put (put (stage base off s) (xreg n) (word n v)) .PC (address base off+4#64)

def storeStep (base : Address) (off : Nat) (s : RAMMachine) (p : Address) (w : Nat)
    (v : BitVec (8*w)) : RAMMachine :=
  put (patch (stage base off s) p w v) .PC (address base off+4#64)

def jumpStep (base : Address) (off : Nat) (s : RAMMachine) (dest : Address) : RAMMachine :=
  put (put (stage base off s) .nextPC dest) .PC dest

def skipStep (base : Address) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put (stage base off s) .PC (address base off+4#64)

structure At {a : Invocation} (load : Load .linuxRV) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some (address load.actualEntry off)
  frame : ResidentFrame a.footprint a.initial s

abbrev ReadableReg (n : Nat) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13

abbrev WritesReg (n : Nat) : Prop := n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12

def HasWord (s : RAMMachine) (n : Nat) (v : Address) : Prop :=
  if n = 0 then v = 0 else s.regs.get? (xreg n) = some (word n v)

theorem stage_frame (a : Invocation) (base : Address) (off : Nat) (s : RAMMachine) :
    ResidentFrame a.footprint s (stage base off s) :=
  resident_put _ _ _ _ (by simp [ScratchRegister])

theorem stage_reads {s : RAMMachine} (base : Address) (off n : Nat) (v : Address)
    (known : ReadableReg n) (h : HasWord s n v) :
    (rX_bits (r (BitVec.ofNat 5 n))).run (stage base off s) = .ok v (stage base off s) := by
  rcases known with rfl | hknown
  · simp only [HasWord] at h
    subst v
    rfl
  · apply xregRead _ _ hknown
    have nonzero : n ≠ 0 := by rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have diff : xreg n ≠ .nextPC := by
      rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa only [HasWord, if_neg nonzero, stage, read_put_other _ _ _ _ diff] using h

theorem one_reg {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off n : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : WritesReg n) (v : Address)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage load.actualEntry off s) (xreg n) (word n v))) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s n v) ∧
      At (a := a) load (regStep load.actualEntry off s n v) (off+4) := by
  have different : Register.nextPC ≠ xreg n := by
    rcases known with rfl | rfl | rfl | rfl | rfl <;> decide
  have next : (put (stage load.actualEntry off s) (xreg n) (word n v)).regs.get? .nextPC =
      some (address load.actualEntry off + 4#64) :=
    (read_put_other _ _ _ _ different).trans (read_put _ _ _)
  have advances := retire_at entry h.frame site h.pc _ effect next
  refine ⟨.next site h.pc advances (.nil _), ⟨?_, ?_⟩⟩
  · rw [regStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact resident_trans (resident_trans (resident_trans h.frame (stage_frame a _ _ _))
      (resident_put _ _ _ _ (xreg_scratch known))) (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem one_store {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (pointer : Address) (width : Nat) (v : BitVec (8*width))
    (scope : siteWrite (key load.actualEntry a) pointer width)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (patch (stage load.actualEntry off s) (a.physical pointer) width v)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (storeStep load.actualEntry off s (a.physical pointer) width v) ∧
      At (a := a) load (storeStep load.actualEntry off s (a.physical pointer) width v) (off+4) := by
  have next : (patch (stage load.actualEntry off s) (a.physical pointer) width v).regs.get? .nextPC =
      some (address load.actualEntry off + 4#64) := by
    have eq (xs : List Nat) (m : RAMMachine) :
        (xs.foldl (fun q i => patchRAM q (a.physical pointer+BitVec.ofNat 64 i)
          ((v >>> (8 * i)).setWidth 8)) m).regs = m.regs := by
      induction xs generalizing m with
      | nil => rfl
      | cons j rest ih => exact ih (patchRAM m _ _)
    unfold patch
    rw [eq]
    exact read_put _ _ _
  have advances := retire_at entry h.frame site h.pc _ effect next
  refine ⟨.next site h.pc advances (.nil _), ⟨?_, ?_⟩⟩
  · rw [storeStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact resident_trans (resident_trans (resident_trans h.frame (stage_frame a _ _ _))
      (patch_frame entry _ _ _ _ scope)) (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem one_jump {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (dest : Address)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage load.actualEntry off s) .nextPC dest)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s dest) ∧
      (jumpStep load.actualEntry off s dest).regs.get? .PC = some dest ∧
      ResidentFrame a.footprint a.initial (jumpStep load.actualEntry off s dest) := by
  have advances := retire_at entry h.frame site h.pc dest effect (read_put _ _ _)
  exact ⟨.next site h.pc advances (.nil _), read_put _ _ _,
    resident_trans (resident_trans (resident_trans h.frame (stage_frame a _ _ _))
      (resident_put _ _ _ _ (by simp [ScratchRegister]))) (resident_put _ _ _ _ (by simp [ScratchRegister]))⟩

theorem one_skip {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (stage load.actualEntry off s)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s (skipStep load.actualEntry off s) ∧
      At (a := a) load (skipStep load.actualEntry off s) (off+4) := by
  have advances := retire_at entry h.frame site h.pc _ effect (read_put _ _ _)
  refine ⟨.next site h.pc advances (.nil _), ⟨?_, ?_⟩⟩
  · rw [skipStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact resident_trans (resident_trans h.frame (stage_frame a _ _ _))
      (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem word_seen {s : RAMMachine} {n : Nat} {v : Address} (h : HasWord s n v)
    (nonzero : n ≠ 0) : s.regs.get? (xreg n) = some (word n v) := by
  simpa only [HasWord, if_neg nonzero] using h

theorem word_set {s : RAMMachine} {base : Address} {off n : Nat} (h : WritesReg n) (v : Address) :
    HasWord (regStep base off s n v) n v := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    (unfold HasWord regStep; rw [read_put_other _ _ _ _ (by decide), read_put]; simp)

theorem regStep_keeps {base : Address} {off n k : Nat} {s : RAMMachine} {v w : Address}
    (h : HasWord s k w) (diff : xreg k ≠ xreg n) (notPC : xreg k ≠ .PC)
    (notNext : xreg k ≠ .nextPC) :
    HasWord (regStep base off s n v) k w := by
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test, regStep, stage, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ diff,
    read_put_other _ _ _ _ notNext] using h

theorem skip_keeps {base : Address} {off n : Nat} {s : RAMMachine} {v : Address}
    (h : HasWord s n v) (notPC : xreg n ≠ .PC) (notNext : xreg n ≠ .nextPC) :
    HasWord (skipStep base off s) n v := by
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test, skipStep, stage, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext] using h

theorem jump_keeps {base : Address} {off n : Nat} {s : RAMMachine} {v dest : Address}
    (h : HasWord s n v) (notPC : xreg n ≠ .PC) (notNext : xreg n ≠ .nextPC) :
    HasWord (jumpStep base off s dest) n v := by
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test, jumpStep, stage, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext] using h

theorem patch_regs (s : RAMMachine) (p : Address) (w : Nat) (v : BitVec (8*w)) :
    (patch s p w v).regs = s.regs := by
  have eq (xs : List Nat) (m : RAMMachine) :
      (xs.foldl (fun q i => patchRAM q (p+BitVec.ofNat 64 i)
        ((v >>> (8 * i)).setWidth 8)) m).regs = m.regs := by
    induction xs generalizing m with
    | nil => rfl
    | cons j rest ih => exact ih (patchRAM m _ _)
  exact eq _ _

theorem store_keeps {base : Address} {off n w : Nat} {s : RAMMachine} {v p : Address}
    {data : BitVec (8*w)} (h : HasWord s n v) (notPC : xreg n ≠ .PC) (notNext : xreg n ≠ .nextPC) :
    HasWord (storeStep base off s p w data) n v := by
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test, storeStep, stage, read_put_other _ _ _ _ notPC, patch_regs,
    read_put_other _ _ _ _ notNext] using h

theorem one_addi {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : instructionAt off = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ADDI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v + sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v + sign_extend (m := 64) imm)) (off+4) := by
  apply one_reg entry h site writes
  rw [encoding]
  exact addi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem one_load8 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg src) (v : Address) (has : HasWord s src v)
    (encoding : instructionAt off = .LOAD (0, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 src), false, 8))
    (scope : siteRead (key load.actualEntry a) v 8) (align : v.toNat % 8 = 0) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s src (mappedBytes (mapping a s) v 8)) ∧
      At (a := a) load (regStep load.actualEntry off s src (mappedBytes (mapping a s) v 8)) (off+4) := by
  apply one_reg entry h site writes
  rw [encoding]
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have zero : v+sign_extend (m := 64) (0#12) = v := by change v+0#64 = v; simp
  have ex := load_word entry f 0 _ src v (stage_reads _ _ _ _ known has) writes
    (zero.symm ▸ scope) (zero.symm ▸ align)
  rw [show (0 : BitVec 12) = 0#12 from rfl, zero] at ex
  exact ex

theorem one_load4 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (v pointer : Address) (has : HasWord s 5 v) (imm : BitVec 12)
    (encoding : instructionAt off = .LOAD (imm, r 5, r 6, true, 4))
    (addr : v+sign_extend (m := 64) imm = pointer)
    (scope : siteRead (key load.actualEntry a) pointer 4) (align : pointer.toNat % 4 = 0) :
    let value := (mappedBytes (mapping a s) pointer 4).zeroExtend 64
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s 6 value) ∧
      At (a := a) load (regStep load.actualEntry off s 6 value) (off+4) := by
  apply one_reg entry h site (by decide)
  rw [encoding]
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have ex := load_used entry f imm v (stage_reads _ _ 5 _ (by decide) has)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem address_aligned {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (off : Nat) (even : off % 2 = 0) :
    Sail.BitVec.access (address load.actualEntry off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have aligned := entry.alignedPC
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem one_branch {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dest : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (v : Address) (has : HasWord s src v)
    (imm : BitVec 13) (eq : Bool)
    (encoding : instructionAt off = .BTYPE (imm, r 0, r (BitVec.ofNat 5 src), if eq then .BEQ else .BNE))
    (target : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry dest)
    (even : dest % 2 = 0) :
    let taken := (v == 0#64) == eq
    let t := if taken then jumpStep load.actualEntry off s (address load.actualEntry dest)
      else skipStep load.actualEntry off s
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (if taken then dest else off+4) := by
  dsimp only
  let staged := stage load.actualEntry off s
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live staged f).2.1
  have pc : staged.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have readSource := stage_reads load.actualEntry off src v known has
  have align := address_aligned entry dest even
  rw [← target] at align
  have yes {ins : instruction}
      (ex : (executeLeaf ins).run staged =
        .ok (.Retire_Success ()) (put staged .nextPC (address load.actualEntry dest)))
      (encoded : instructionAt off = ins) :
      Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s (address load.actualEntry dest)) ∧
      At (a := a) load (jumpStep load.actualEntry off s (address load.actualEntry dest)) dest := by
    obtain ⟨run, p, f⟩ := one_jump entry h site (address load.actualEntry dest) (encoded.symm ▸ ex)
    exact ⟨run, ⟨p, f⟩⟩
  have no {ins : instruction}
      (ex : (executeLeaf ins).run staged = .ok (.Retire_Success ()) staged)
      (encoded : instructionAt off = ins) :=
    one_skip entry h site (encoded.symm ▸ ex)
  cases eq
  · have result := branchNe staged _ imm _ v pc readSource align compressed
    rw [target] at result
    by_cases zero : v = 0#64
    · simp only [if_pos zero] at result
      simpa [zero] using no (ins := .BTYPE (imm, r 0, r (BitVec.ofNat 5 src), .BNE)) result encoding
    · simp only [if_neg zero] at result
      simpa [zero] using yes (ins := .BTYPE (imm, r 0, r (BitVec.ofNat 5 src), .BNE)) result encoding
  · have result := branchEq staged _ imm _ v pc readSource align compressed
    rw [target] at result
    by_cases zero : v = 0#64
    · simp only [if_pos zero] at result
      simpa [zero] using yes (ins := .BTYPE (imm, r 0, r (BitVec.ofNat 5 src), .BEQ)) result encoding
    · simp only [if_neg zero] at result
      simpa [zero] using no (ins := .BTYPE (imm, r 0, r (BitVec.ofNat 5 src), .BEQ)) result encoding

theorem one_jal {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off dest : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (imm : BitVec 21) (encoding : instructionAt off = .JAL (imm, r 0))
    (target : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry dest)
    (even : dest % 2 = 0) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
      (jumpStep load.actualEntry off s (address load.actualEntry dest)) ∧
    At (a := a) load (jumpStep load.actualEntry off s (address load.actualEntry dest)) dest := by
  let staged := stage load.actualEntry off s
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live staged f).2.1
  have pc : staged.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have align := target.symm ▸ address_aligned entry dest even
  have ex := jump staged _ _ imm pc (read_put _ _ _) align compressed
  rw [target] at ex
  obtain ⟨run, p, f⟩ := one_jump entry h site (address load.actualEntry dest) (encoding.symm ▸ ex)
  exact ⟨run, ⟨p, f⟩⟩

theorem one_return {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (encoding : instructionAt off = .JALR (0, r 1, r 0)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s (returnPC load)) ∧
      (jumpStep load.actualEntry off s (returnPC load)).regs.get? .PC = some (returnPC load) ∧
      ResidentFrame a.footprint a.initial (jumpStep load.actualEntry off s (returnPC load)) := by
  let staged := stage load.actualEntry off s
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have live := entry.live staged f
  have atLink : staged.regs.get? .x1 = some (returnPC load) := by
    rw [← f.1 .x1 (by simp [ScratchRegister])]
    exact entry.link
  have effect := run_link_return staged (returnPC load) _ atLink (read_put _ _ _) entry.alignedLink live.2.1 live.2.2
  exact one_jump entry h site (returnPC load) (encoding.symm ▸ effect)

theorem one_store4 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off base src : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : instructionAt off = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 4))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : siteWrite (key load.actualEntry a) dest 4) (align : dest.toNat % 4 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 4 (value.setWidth (8*4))
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off+4) := by
  apply one_store entry h site dest 4 _ scope
  rw [encoding]
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have ex := store4 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem one_store8 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off base src : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : instructionAt off = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 8))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : siteWrite (key load.actualEntry a) dest 8) (align : dest.toNat % 8 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 8 (value.setWidth (8*8))
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off+4) := by
  apply one_store entry h site dest 8 _ scope
  rw [encoding]
  have f := resident_trans h.frame (stage_frame a load.actualEntry off s)
  have ex := store8 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem one_add {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : instructionAt off = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .ADD)) :
    let t := regStep load.actualEntry off s dst (x+y)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off+4) := by
  apply one_reg entry h site writes
  rw [encoding]
  exact addReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : instructionAt off = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x-y)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off+4) := by
  apply one_reg entry h site writes
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

end Quic.AllocSlot.RISCV64
