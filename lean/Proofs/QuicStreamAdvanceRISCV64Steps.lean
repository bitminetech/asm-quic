import Proofs.QuicHeapFreeRISCV64Fetch
import Proofs.QuicStreamAdvanceRISCV64Memory

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.RISCV64 (Condition branch_effect jump)

theorem raw_append {base heap : Address} {s u t : RAMMachine} {xs ys : List Event}
    (x : Steps base heap xs s u) (y : Steps base heap ys u t) : Steps base heap (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc ran _ ih => exact .wrapper site pc ran (ih y)
  | callee site pc ran _ ih => exact .callee site pc ran (ih y)

theorem embed_callee {base heap : Address} {s t : RAMMachine} {events}
    (path : Quic.HeapFree.RISCV64.Steps heap events s t) : Steps base heap events s t := by
  induction path with
  | nil => exact .stop _
  | next site pc ran _ ih => exact .callee site pc ran ih

open Quic.HeapFree.RISCV64 (PresentAfter present_put present_patch)

structure Tracked (base heap : Address) (es : List Event) (s t : RAMMachine) : Prop where
  steps : Steps base heap es s t
  present : PresentAfter s t

theorem steps_append {base heap : Address} {s u t : RAMMachine} {xs ys : List Event}
    (x : Tracked base heap xs s u) (y : Tracked base heap ys u t) :
    Tracked base heap (xs ++ ys) s t :=
  ⟨raw_append x.steps y.steps,x.present.trans y.present⟩

def address (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off

def stage (base : Address) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put s .nextPC (address base off + BitVec.ofNat 64 (instructionWidth off))

def regStep (base : Address) (off : Nat) (s : RAMMachine) (n : Nat) (v : Address) : RAMMachine :=
  put (put (stage base off s) (xreg n) (word n v)) .PC (address base off+BitVec.ofNat 64 (instructionWidth off))

def storeStep (base : Address) (off : Nat) (s : RAMMachine) (p : Address) (w : Nat)
    (v : BitVec (8*w)) : RAMMachine :=
  put (patch (stage base off s) p w v) .PC (address base off+BitVec.ofNat 64 (instructionWidth off))

def jumpStep (base : Address) (off : Nat) (s : RAMMachine) (dest : Address) : RAMMachine :=
  put (put (stage base off s) .nextPC dest) .PC dest

def skipStep (base : Address) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put (stage base off s) .PC (address base off+BitVec.ofNat 64 (instructionWidth off))

structure At {a : Invocation} (load : Load .linuxRV) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some (address load.actualEntry off)
  frame : CallFrame a s

abbrev ReadableReg (n : Nat) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13

abbrev WritesReg (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13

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
    have nonzero : n ≠ 0 := by rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have diff : xreg n ≠ .nextPC := by
      rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa only [HasWord, if_neg nonzero, stage, read_put_other _ _ _ _ diff] using h

theorem retire_linked_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : Loaded load a) (atSite : At (a := a) load s off) (site : off ∈ rvSites) (next : Address)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put after .PC next) := by
  obtain ⟨_, compressed, landing⟩ := entry.live s atSite.frame
  exact retire_at entry atSite.frame site atSite.pc (instructionAt off) next
    (decode_image s off site compressed landing) effect atNext

theorem one_reg {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off n : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : WritesReg n) (v : Address)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage load.actualEntry off s) (xreg n) (word n v))) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s n v) ∧
      At (a := a) load (regStep load.actualEntry off s n v) (off + instructionWidth off) := by
  have different : Register.nextPC ≠ xreg n := by
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have next : (put (stage load.actualEntry off s) (xreg n) (word n v)).regs.get? .nextPC =
      some (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off)) :=
    (read_put_other _ _ _ _ different).trans (read_put _ _ _)
  have advances := retire_linked_at entry h site _ effect next
  refine ⟨⟨Steps.wrapper site h.pc advances (.stop _),
    ((present_put _ _ _).trans (present_put _ _ _)).trans (present_put _ _ _)⟩, ⟨?_, ?_⟩⟩
  · rw [regStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact ((h.frame.trans (stage_frame a _ _ _)).regWrite n known v).pc _

theorem one_store {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (pointer : Address) (width : Nat) (v : BitVec (8*width))
    (scope : canWrite (buffers a) pointer width)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (patch (stage load.actualEntry off s) (a.physical pointer) width v)) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s
        (storeStep load.actualEntry off s (a.physical pointer) width v) ∧
      At (a := a) load (storeStep load.actualEntry off s (a.physical pointer) width v) (off + instructionWidth off) := by
  have next : (patch (stage load.actualEntry off s) (a.physical pointer) width v).regs.get? .nextPC =
      some (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off)) := by
    have eq (xs : List Nat) (m : RAMMachine) :
        (xs.foldl (fun q i => patchRAM q (a.physical pointer+BitVec.ofNat 64 i)
          ((v >>> (8 * i)).setWidth 8)) m).regs = m.regs := by
      induction xs generalizing m with
      | nil => rfl
      | cons j rest ih => exact ih (patchRAM m _ _)
    unfold patch
    rw [eq]
    exact read_put _ _ _
  have advances := retire_linked_at entry h site _ effect next
  refine ⟨⟨Steps.wrapper site h.pc advances (.stop _),
    ((present_put _ _ _).trans (present_patch _ _ _ _)).trans (present_put _ _ _)⟩, ⟨?_, ?_⟩⟩
  · rw [storeStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact CallFrame.trans (CallFrame.trans (CallFrame.trans h.frame (stage_frame a _ _ _))
      (patch_frame entry _ _ _ _ scope)) (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem one_jump {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (dest : Address)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage load.actualEntry off s) .nextPC dest)) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s dest) ∧
      (jumpStep load.actualEntry off s dest).regs.get? .PC = some dest ∧
      CallFrame a (jumpStep load.actualEntry off s dest) := by
  have advances := retire_linked_at entry h site dest effect (read_put _ _ _)
  exact ⟨⟨Steps.wrapper site h.pc advances (.stop _),
    ((present_put _ _ _).trans (present_put _ _ _)).trans (present_put _ _ _)⟩, read_put _ _ _,
    CallFrame.trans (CallFrame.trans (CallFrame.trans h.frame (stage_frame a _ _ _))
      (resident_put _ _ _ _ (by simp [ScratchRegister]))) (resident_put _ _ _ _ (by simp [ScratchRegister]))⟩

theorem one_skip {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (effect : (executeLeaf (instructionAt off)).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (stage load.actualEntry off s)) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s (skipStep load.actualEntry off s) ∧
      At (a := a) load (skipStep load.actualEntry off s) (off + instructionWidth off) := by
  have advances := retire_linked_at entry h site _ effect (read_put _ _ _)
  refine ⟨⟨Steps.wrapper site h.pc advances (.stop _),
    ((present_put _ _ _)).trans (present_put _ _ _)⟩, ⟨?_, ?_⟩⟩
  · rw [skipStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact CallFrame.trans (CallFrame.trans h.frame (stage_frame a _ _ _))
      (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem word_seen {s : RAMMachine} {n : Nat} {v : Address} (h : HasWord s n v)
    (nonzero : n ≠ 0) : s.regs.get? (xreg n) = some (word n v) := by
  simpa only [HasWord, if_neg nonzero] using h

theorem word_set {s : RAMMachine} {base : Address} {off n : Nat} (h : WritesReg n) (v : Address) :
    HasWord (regStep base off s n v) n v := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

theorem one_addi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ADDI)) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v + sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v + sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  exact addi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem one_load8 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), false, 8))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 8) :
    let next := regStep load.actualEntry off s dst
      (mappedBytes (mapping a s) dest 8)
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s next ∧
      At (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  subst dest
  exact load_word entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem address_aligned {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    (off : Nat) (even : off % 2 = 0) :
    Sail.BitVec.access (address load.actualEntry off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have aligned := entry.codeAligned.1
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem one_jal {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off dest : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (imm : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .JAL (imm, r 0))
    (target : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry dest)
    (even : dest % 2 = 0) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s
      (jumpStep load.actualEntry off s (address load.actualEntry dest)) ∧
    At (a := a) load (jumpStep load.actualEntry off s (address load.actualEntry dest)) dest := by
  let staged := stage load.actualEntry off s
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live staged f).2.1
  have pc : staged.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have align := target.symm ▸ address_aligned entry dest even
  have ex := jump staged _ _ imm pc (read_put _ _ _) align compressed
  rw [target] at ex
  obtain ⟨run, p, f⟩ := one_jump entry h site (address load.actualEntry dest) (by unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf; rw [encoding]; exact ex)
  exact ⟨run, ⟨p, f⟩⟩

theorem one_return {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (link : s.regs.get? .x1 = some (continuation load))
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .JALR (0, r 1, r 0)) :
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s (continuation load)) ∧
      (jumpStep load.actualEntry off s (continuation load)).regs.get? .PC = some (continuation load) ∧
      CallFrame a (jumpStep load.actualEntry off s (continuation load)) := by
  let staged := stage load.actualEntry off s
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have live := entry.live staged f
  have atLink : staged.regs.get? .x1 = some (continuation load) := by
    exact (read_put_other _ _ _ _ (by decide)).trans link
  have effect := run_link_return staged (continuation load) _ atLink (read_put _ _ _) entry.returnAligned live.2.1 live.2.2
  exact one_jump entry h site (continuation load) (by unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf; rw [encoding]; exact effect)

theorem one_store8 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off base src : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 8))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 8) (align : dest.toNat % 8 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 8 (value.setWidth (8*8))
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dest 8 _ scope
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have ex := store8 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem one_add {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .ADD)) :
    let t := regStep load.actualEntry off s dst (x+y)
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  exact addReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem one_branch {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (cond : Condition) (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), cond.op))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if cond.holds x y then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if cond.holds x y then target else off + instructionWidth off
    Tracked load.actualEntry a.callee.actualEntry [observe (address load.actualEntry off) off s] s t ∧ At (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.live st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := branch_effect st _ _ _ _ imm _ _ cond pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : cond.holds x y
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site _ (by unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site (by unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf; rw [encoding]; exact effect)

theorem pc_relative (base : Address) {off dest : Nat} (imm : Address)
    (eq : BitVec.ofNat 64 off + imm = BitVec.ofNat 64 dest) :
    address base off + imm = address base dest := by
  rw [address, BitVec.add_assoc, eq, address]

theorem callEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (r 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + sign_extend (m := 64) offset)) .x1 next) := by
  have link (m : RAMMachine) : (wX_bits (r 1) next).run m = .ok () (put m .x1 next) := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, link]


def callStep (base dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base 126 s) .nextPC dest) .x1 (address base 130)) .PC dest

theorem one_call {a : Invocation} {l : Load .linuxRV} (entry : Loaded l a) {s : RAMMachine}
    (h : At (a := a) l s 126)
    (target : address l.actualEntry 126 + sign_extend (m := 64) (-40686 : BitVec 21) = a.callee.actualEntry) :
    let t := callStep l.actualEntry a.callee.actualEntry s
    Tracked l.actualEntry a.callee.actualEntry [observe (address l.actualEntry 126) 126 s] s t ∧
      t.regs.get? .PC = some a.callee.actualEntry ∧ CallFrame a t := by
  let st := stage l.actualEntry 126 s
  have f := h.frame.trans (stage_frame a l.actualEntry 126 s)
  have pc : st.regs.get? .PC = some (address l.actualEntry 126) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address l.actualEntry 130) := by
    unfold st stage
    rw [read_put,address,address,BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access a.callee.actualEntry 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have h := entry.codeAligned.2; omega)
  have effect := callEffect st _ _ (-40686) pc next (target.symm ▸ aligned) (entry.live _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at entry h (by decide) a.callee.actualEntry effect
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  have g := f.scratch .nextPC a.callee.actualEntry (by simp [ScratchRegister]) f.present.1 f.present.2
  exact ⟨⟨Steps.wrapper (by decide) h.pc ran (.stop _),
    (((present_put _ _ _).trans (present_put _ _ _)).trans (present_put _ _ _)).trans
      (present_put _ _ _)⟩,read_put _ _ _,
    (g.bookkeeping .x1 (address l.actualEntry 130) (Or.inl rfl) g.present.1 g.present.2).pc _⟩

end Quic.StreamAdvance.RISCV64
