import Proofs.QuicRangesAddRISCV64Scalar

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Event)
open Quic.CrxTouches.Registered (Obs Fits Chain)

def siteObs (load : Load .linuxRV) (off width : Nat) (data : List Event := []) : Obs :=
  let pc := atOffset load.actualEntry off
  ⟨⟨.fetch, pc, if pc.toNat % 4 = 0 then 4 else width⟩, data, []⟩

theorem site_bound (off : Nat) (member : off ∈ offsets) : off+4 ≤ image.length :=
  of_decide_eq_true (List.all_eq_true.mp image_bound _ member)

theorem site_apart {load : Load .linuxRV} {c : Invocation}
    (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (off : Nat) (member : off ∈ offsets) :
    atOffset load.actualEntry off ≠ continuation load := by
  intro same
  have extent := loans.code
  change load.actualEntry.toNat + image.length ≤ 2^64 at extent
  have bound := site_bound off member
  have size : image.length = 248 := by decide +kernel
  apply loans.continuationCode
  change load.actualEntry.toNat ≤ (continuation load).toNat ∧
    (continuation load).toNat < load.actualEntry.toNat + image.length
  rw [← same, atOffset, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : load.actualEntry.toNat + off < 2^64)]
  omega

theorem site_fetch_safe {load : Load .linuxRV} {c : Invocation}
    (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (off width : Nat) (member : off ∈ offsets) (validWidth : 0 < width ∧ width ≤ 4)
    (data : List Event) :
    safe .linuxRV image (bytes c c.state) (layout load c) (siteObs load off width data).fetch := by
  have extent := loans.code
  change load.actualEntry.toNat + image.length ≤ 2^64 at extent
  have bound := site_bound off member
  have size : image.length = 248 := by decide +kernel
  let pc := atOffset load.actualEntry off
  have address : pc.toNat = load.actualEntry.toNat+off := by
    simp only [pc, atOffset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : load.actualEntry.toNat + off < 2^64)]
  change 0 < (if pc.toNat % 4 = 0 then 4 else width) ∧
    (load.actualEntry.toNat ≤ pc.toNat ∧
      pc.toNat + (if pc.toNat % 4 = 0 then 4 else width) ≤ load.actualEntry.toNat + image.length)
  split <;> omega

theorem site_next (load : Load .linuxRV) (off width : Nat) :
    atOffset load.actualEntry off + BitVec.ofNat 64 width = atOffset load.actualEntry (off+width) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

def stage (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) : RAMMachine :=
  put s .nextPC (atOffset load.actualEntry (off+width))

def advance (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) (dst : ScratchGPR)
    (value : Address) : RAMMachine :=
  put (ScratchGPR.put (stage load s off width) dst value) .PC (atOffset load.actualEntry (off+width))

theorem stage_live {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} (live : Tracked c s)
    (off width : Nat) : Tracked c (stage load s off width) :=
  stable_put c live _ _ (by simp [ScratchRegister])

theorem stage_pc (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) :
    (stage load s off width).regs.get? .PC = s.regs.get? .PC :=
  read_put_other _ _ _ _ (by decide)

theorem advance_live {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} (live : Tracked c s)
    (off width : Nat) (dst : ScratchGPR) (v : Address) : Tracked c (advance load s off width dst v) :=
  stable_put c (ScratchGPR.stable_put c (stage_live live off width) dst v) _ _ (by simp [ScratchRegister])

theorem advance_pc (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) (dst : ScratchGPR)
    (v : Address) : (advance load s off width dst v).regs.get? .PC =
      some (atOffset load.actualEntry (off+width)) :=
  read_put _ _ _

theorem advance_data (c : Invocation) (load : Load .linuxRV) (s : RAMMachine) (off width : Nat)
    (dst : ScratchGPR) (v : Address) : bytes c (advance load s off width dst v) = bytes c s := by
  rw [advance, put_bytes, ScratchGPR.put_bytes, stage, put_bytes]

theorem advance_reg (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) (dst : ScratchGPR)
    (v : Address) : ScratchGPR.get (advance load s off width dst v) dst = some v := by
  rw [advance, ScratchGPR.get_pc, ScratchGPR.get_same]

theorem decode_site {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    {ast : instruction}
    (admitted : Admitted load c) (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (listed : expandedAt off = some (width, ast)) :
    ∃ raw, fetchDecode.run s = .ok (some (width, raw)) s ∧ expand raw = ast := by
  obtain ⟨w, raw, fetched, expanded⟩ := decoded_at load c s off admitted live member pc
  rw [listed, Option.some.injEq, Prod.mk.injEq] at expanded
  obtain ⟨rfl, rfl⟩ := expanded
  exact ⟨raw, fetched, rfl⟩

theorem step_addi {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src : regidx) (dst : ScratchGPR) (v : Address)
    (listed : expandedAt off = some (width, .ITYPE (imm, src, dst.index, .ADDI)))
    (known : (rX_bits src).run (stage load s off width) = .ok v (stage load s off width)) :
    transition load s (siteObs load off width) (advance load s off width dst (v + imm.signExtend 64)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    exact execute_addi _ imm src dst v known
  · rw [dst.put_next]
    exact read_put _ _ _

theorem step_add {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (src rhs : regidx) (dst : ScratchGPR) (v w : Address)
    (listed : expandedAt off = some (width, .RTYPE (rhs, src, dst.index, .ADD)))
    (known : (rX_bits src).run (stage load s off width) = .ok v (stage load s off width))
    (other : (rX_bits rhs).run (stage load s off width) = .ok w (stage load s off width)) :
    transition load s (siteObs load off width) (advance load s off width dst (v + w)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    exact execute_add _ src rhs dst v w known other
  · rw [dst.put_next]
    exact read_put _ _ _

theorem step_sub {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (src rhs : regidx) (dst : ScratchGPR) (v w : Address)
    (listed : expandedAt off = some (width, .RTYPE (rhs, src, dst.index, .SUB)))
    (known : (rX_bits src).run (stage load s off width) = .ok v (stage load s off width))
    (other : (rX_bits rhs).run (stage load s off width) = .ok w (stage load s off width)) :
    transition load s (siteObs load off width) (advance load s off width dst (v - w)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    exact execute_sub _ src rhs dst v w known other
  · rw [dst.put_next]
    exact read_put _ _ _

theorem step_slli {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 6) (src : regidx) (dst : ScratchGPR) (v : Address)
    (listed : expandedAt off = some (width, .SHIFTIOP (imm, src, dst.index, .SLLI)))
    (known : (rX_bits src).run (stage load s off width) = .ok v (stage load s off width)) :
    transition load s (siteObs load off width) (advance load s off width dst (v <<< imm.toNat)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    exact execute_slli _ imm src dst v known
  · rw [dst.put_next]
    exact read_put _ _ _

theorem step_srli {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 6) (src : regidx) (dst : ScratchGPR) (v : Address)
    (listed : expandedAt off = some (width, .SHIFTIOP (imm, src, dst.index, .SRLI)))
    (known : (rX_bits src).run (stage load s off width) = .ok v (stage load s off width)) :
    transition load s (siteObs load off width) (advance load s off width dst (v >>> imm.toNat)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    exact execute_srli _ imm src dst v known
  · rw [dst.put_next]
    exact read_put _ _ _

theorem step_load_word {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src dst : ScratchGPR) (v : Address)
    (listed : expandedAt off = some (width, .LOAD (imm, src.index, dst.index, false, 8)))
    (known : ScratchGPR.get s src = some v)
    (grant : readGrant c (stage load s off width) (v + imm.signExtend 64) 8)
    (fits : (v + imm.signExtend 64).toNat+8 ≤ 2^64) :
    transition load s (siteObs load off width [⟨.read, v + imm.signExtend 64, 8⟩])
      (advance load s off width dst (readWord (bytes c s) (v + imm.signExtend 64).toNat)) := by
  let staged := stage load s off width
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded, run_bind, src.read s v known]
    rfl
  · rw [site_next, execute, expanded]
    change (execute_LOAD imm src.index dst.index false 8).run staged = _
    have source := src.read staged v ((src.get_stage _ _).trans known)
    rw [execute_load_word imm src.index dst.index source grant, run_bind]
    rw [word_mapping admitted (stage_live live off width) _ fits, show bytes c staged = bytes c s from rfl, dst.write]
    rfl
  · rw [dst.put_next]
    exact read_put _ _ _

theorem step_load_byte {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src dst : ScratchGPR) (v : Address)
    (listed : expandedAt off = some (width, .LOAD (imm, src.index, dst.index, true, 1)))
    (known : ScratchGPR.get s src = some v)
    (grant : readGrant c (stage load s off width) (v + imm.signExtend 64) 1) :
    transition load s (siteObs load off width [⟨.read, v + imm.signExtend 64, 1⟩])
      (advance load s off width dst (((bytes c s (v + imm.signExtend 64).toNat).toBitVec.zeroExtend 64))) := by
  let staged := stage load s off width
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded, run_bind, src.read s v known]
    rfl
  · rw [site_next, execute, expanded]
    change (execute_LOAD imm src.index dst.index true 1).run staged = _
    have source := src.read staged v ((src.get_stage _ _).trans known)
    rw [execute_load_byte imm src.index dst.index source grant, run_bind]
    rw [byte_mapping admitted (stage_live live off width) _, show bytes c staged = bytes c s from rfl, dst.write]
    rfl
  · rw [dst.put_next]
    exact read_put _ _ _

def branchCond (lhs rhs : Address) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

set_option linter.unusedSimpArgs false in
theorem execute_branch (s : RAMMachine) (pc : Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s)
    (right : (rX_bits rs2).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (op : bop) (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) :
    (execute_BTYPE imm rs2 rs1 op).run s =
      .ok (.Retire_Success ()) (if branchCond lhs rhs op then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  rcases supported with rfl | rfl | rfl | rfl
  all_goals
    simp only [execute_BTYPE, run_bind, left, right, run_pure, zopz0zI_u, zopz0zKzJ_u,
      Sail.BitVec.toNatInt, branchCond]
    split <;> rename_i h <;>
      simp [h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]
    all_goals first
      | change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega


theorem address_aligned (base : Address) (modulus : base.toNat % 4 = 0) (off : Nat)
    (even : off % 2 = 0) : Sail.BitVec.access (atOffset base off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have baseEven : base.toNat % 2 = 0 := by omega
  rw [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), baseEven, even]

def branchState (load : Load .linuxRV) (s : RAMMachine) (off width dest : Nat) (taken : Bool) :
    RAMMachine :=
  let u := stage load s off width
  if taken then put (put u .nextPC (atOffset load.actualEntry dest)) .PC (atOffset load.actualEntry dest)
  else put u .PC (atOffset load.actualEntry (off+width))

theorem branch_pc (load : Load .linuxRV) (s : RAMMachine) (off width dest : Nat) (taken : Bool) :
    (branchState load s off width dest taken).regs.get? .PC =
      some (atOffset load.actualEntry (if taken then dest else off+width)) := by
  cases taken <;> simp [branchState, read_put]

theorem branch_reg (load : Load .linuxRV) (s : RAMMachine) (off width dest : Nat) (taken : Bool)
    (r : ScratchGPR) :
    ScratchGPR.get (branchState load s off width dest taken) r = ScratchGPR.get s r := by
  cases taken <;> simp [branchState, stage, ScratchGPR.get_stage, ScratchGPR.get_pc]

theorem branch_bytes (c : Invocation) (load : Load .linuxRV) (s : RAMMachine)
    (off width dest : Nat) (taken : Bool) : bytes c (branchState load s off width dest taken) = bytes c s := by
  cases taken <;> rfl

theorem branch_live {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} (live : Tracked c s)
    (off width dest : Nat) (taken : Bool) : Tracked c (branchState load s off width dest taken) := by
  cases taken
  · exact stable_put c (stage_live live off width) _ _ (by simp [ScratchRegister])
  · exact stable_put c (stable_put c (stage_live live off width) _ _ (by simp [ScratchRegister]))
      _ _ (by simp [ScratchRegister])

theorem step_branch {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width dest : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 13) (left right : ScratchGPR) (x y : Address) (op : bop)
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (listed : expandedAt off = some (width, .BTYPE (imm, right.index, left.index, op)))
    (xVal : ScratchGPR.get s left = some x) (yVal : ScratchGPR.get s right = some y)
    (target : BitVec.ofNat 64 off + imm.signExtend 64 = BitVec.ofNat 64 dest)
    (aligned : dest % 2 = 0) :
    transition load s (siteObs load off width) (branchState load s off width dest (branchCond x y op)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  let u := stage load s off width
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry off) := (stage_pc _ _ _ _).trans pc
  obtain ⟨compressed, _, _⟩ := admitted.fetchGrants u off (stage_live live off width).1 member uPc
  have xRead := left.read u x ((left.get_stage _ _).trans xVal)
  have yRead := right.read u y ((right.get_stage _ _).trans yVal)
  have destAddr : atOffset load.actualEntry off + sign_extend (m := 64) imm = atOffset load.actualEntry dest := by
    change (load.actualEntry + BitVec.ofNat 64 off) + imm.signExtend 64 = _
    rw [BitVec.add_assoc, target]
    rfl
  have retired := execute_branch u (atOffset load.actualEntry off) imm left.index right.index x y
    uPc xRead yRead (by rw [destAddr]; exact address_aligned _ admitted.alignedEntry _ aligned) compressed op supported
  rw [destAddr] at retired
  generalize takenDef : branchCond x y op = taken
  rw [takenDef] at retired
  cases taken
  · simp only [Bool.false_eq_true, if_false] at retired
    change transition load s _ (put u .PC (atOffset load.actualEntry (off+width)))
    apply fetched_step member (site_apart loans off member) pc decoded
    · unfold observe
      rw [expanded]
      rfl
    · rw [site_next, execute, expanded]
      exact retired
    · exact read_put _ _ _
  · simp only [if_true] at retired
    change transition load s _ (put (put u .nextPC (atOffset load.actualEntry dest)) .PC (atOffset load.actualEntry dest))
    apply fetched_step member (site_apart loans off member) pc decoded
    · unfold observe
      rw [expanded]
      rfl
    · rw [site_next, execute, expanded]
      exact retired
    · exact read_put _ _ _

theorem advance_other (load : Load .linuxRV) (s : RAMMachine) (off width : Nat)
    (dst other : ScratchGPR) (v : Address) (distinct : other ≠ dst) :
    ScratchGPR.get (advance load s off width dst v) other = ScratchGPR.get s other := by
  rw [advance, ScratchGPR.get_pc, ScratchGPR.get_other _ _ _ _ distinct, stage, ScratchGPR.get_stage]

def returnState (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) : RAMMachine :=
  put (put (stage load s off width) .nextPC (continuation load)) .PC (continuation load)

theorem return_live {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} (live : Tracked c s)
    (off width : Nat) : Tracked c (returnState load s off width) := by
  exact stable_put c (stable_put c (stage_live live off width) _ _ (by simp [ScratchRegister]))
    _ _ (by simp [ScratchRegister])

theorem return_bytes (c : Invocation) (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) :
    bytes c (returnState load s off width) = bytes c s := rfl

theorem return_pc (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) :
    (returnState load s off width).regs.get? .PC = some (continuation load) := read_put _ _ _

theorem return_reg (load : Load .linuxRV) (s : RAMMachine) (off width : Nat) (r : ScratchGPR) :
    ScratchGPR.get (returnState load s off width) r = ScratchGPR.get s r := by
  rw [returnState, ScratchGPR.get_pc, ScratchGPR.get_stage, stage, ScratchGPR.get_stage]

theorem step_ret {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (listed : expandedAt off = some (width, .JALR (0, .Regidx 1, .Regidx 0))) :
    transition load s (siteObs load off width) (returnState load s off width) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  let u := stage load s off width
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry off) := (stage_pc _ _ _ _).trans pc
  have uLive := stage_live (load := load) live off width
  obtain ⟨compressed, landing, _⟩ := admitted.fetchGrants u off uLive.1 member uPc
  have link := (uLive.1.1 .x1 (by simp [ScratchRegister])).symm.trans admitted.link
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    exact run_link_return u _ _ link (read_put _ _ _) admitted.alignedReturn compressed landing
  · exact read_put _ _ _

theorem stage_read (load : Load .linuxRV) (s : RAMMachine) (off width : Nat)
    (src : ScratchGPR) (v : Address) (known : ScratchGPR.get s src = some v) :
    (rX_bits src.index).run (stage load s off width) = .ok v (stage load s off width) :=
  src.read _ v ((src.get_stage _ _).trans known)

theorem step_jump {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width dest : Nat}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 21) (listed : expandedAt off = some (width, .JAL (imm, .Regidx 0)))
    (target : BitVec.ofNat 64 off + imm.signExtend 64 = BitVec.ofNat 64 dest)
    (aligned : dest % 2 = 0) :
    transition load s (siteObs load off width) (branchState load s off width dest true) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site admitted live member pc listed
  let u := stage load s off width
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry off) := (stage_pc _ _ _ _).trans pc
  obtain ⟨compressed, _, _⟩ := admitted.fetchGrants u off (stage_live live off width).1 member uPc
  have destAddr : atOffset load.actualEntry off + sign_extend (m := 64) imm = atOffset load.actualEntry dest := by
    change (load.actualEntry + BitVec.ofNat 64 off) + imm.signExtend 64 = _
    rw [BitVec.add_assoc, target]
    rfl
  have alignedTarget : Sail.BitVec.access (atOffset load.actualEntry off + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [destAddr]
    exact address_aligned _ admitted.alignedEntry _ aligned
  apply fetched_step member (site_apart loans off member) pc decoded
  · unfold observe
    rw [expanded]
    rfl
  · rw [site_next, execute, expanded]
    change (execute_JAL imm (.Regidx 0)).run u =
      .ok (.Retire_Success ()) (put u .nextPC (atOffset load.actualEntry dest))
    have next : (get_next_pc ()).run u = .ok (atOffset load.actualEntry (off+width)) u :=
      run_read u .nextPC _ (read_put _ _ _)
    simp only [execute_JAL, run_bind, run_read u .PC _ uPc, next]
    rw [permit_jump u _ alignedTarget compressed]
    rw [destAddr]
    rfl
  · exact read_put _ _ _

end Quic.RangesAdd.RISCV64
