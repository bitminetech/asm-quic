import Proofs.QuicHeapAllocRISCV64Step
import Proofs.QuicOnClientHelloRoute
import Proofs.QuicOnClientHelloRISCV64Bytes
import Expected.QuicOnClientHelloRISCV64Platform
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicOnClientHelloRISCV64Fetch

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.RISCV64 (Condition branch_effect jump)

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

structure At {a : Invocation} (load : Load .linuxRV) (s : RAMMachine) (off : Nat) (origin : RAMMachine := a.initial) : Prop where
  pc : s.regs.get? .PC = some (address load.actualEntry off)
  frame : CallFrame a s origin

abbrev ReadableReg (n : Nat) : Prop :=
  n = 0 ∨ ValidReg n

abbrev WritesReg (n : Nat) : Prop := ValidReg n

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
    have nonzero : n ≠ 0 := by rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have diff : xreg n ≠ .nextPC := by
      rcases hknown with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa only [HasWord, if_neg nonzero, stage, read_put_other _ _ _ _ diff] using h

open Quic.HeapAlloc.RISCV64 (KeepsRegs)

structure Runs (a : Invocation) (es : List Event) (s t : RAMMachine) : Prop where
  path : Path engine .linuxRV (buffers a) es s t
  known : KeepsRegs s t

theorem Runs.append {a : Invocation} {xs ys : List Event} {s u t : RAMMachine}
    (h : Runs a xs s u) (k : Runs a ys u t) : Runs a (xs ++ ys) s t :=
  ⟨h.path.append k.path, h.known.trans k.known⟩

variable {origin : RAMMachine}

theorem retire_linked_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : Loaded load a) (atSite : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s) (next : Address)
    (effect : (executeLeaf op).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    Path engine .linuxRV (buffers a) [observe (address load.actualEntry off) off s] s (put after .PC next) := by
  obtain ⟨_, compressed, _⟩ := entry.controls s atSite.frame
  have addr : (buffers a).entry = load.actualEntry := entry.located.entry
  have even : (buffers a).entry.toNat % 2 = 0 := by
    rw [addr]
    have := entry.alignment
    omega
  have image := entry.wrapperFetch s atSite.frame.platform off site
  have pc := atSite.pc
  unfold stage address at effect
  unfold address at pc ⊢
  rw [← addr] at effect pc ⊢
  exact wrapperAt entry.geometry even site pc compressed op dec image next effect atNext (.nil _)

theorem one_reg {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off n : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : WritesReg n) (v : Address)
    (allow : duringCall (xreg n) ∨ a.initial.regs.get? (xreg n) = some (word n v))
    (effect : (executeLeaf op).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage load.actualEntry off s) (xreg n) (word n v))) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s n v) ∧
      At (origin := origin) (a := a) load (regStep load.actualEntry off s n v) (off + instructionWidth off) := by
  have different : Register.nextPC ≠ xreg n := by
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have next : (put (stage load.actualEntry off s) (xreg n) (word n v)).regs.get? .nextPC =
      some (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off)) :=
    (read_put_other _ _ _ _ different).trans (read_put _ _ _)
  have advances := retire_linked_at entry h site dec _ effect next
  refine ⟨⟨advances, (((KeepsRegs.refl s).set _ _).set _ _).set _ _⟩, ⟨?_, ?_⟩⟩
  · rw [regStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact ((h.frame.next _).update _ _ allow).pc _

theorem one_store {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (pointer : Address) (width : Nat) (v : BitVec (8*width))
    (scope : canWrite (buffers a) pointer width)
    (effect : (executeLeaf op).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (patch (stage load.actualEntry off s) (a.physical pointer) width v)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (storeStep load.actualEntry off s (a.physical pointer) width v) ∧
      At (origin := origin) (a := a) load (storeStep load.actualEntry off s (a.physical pointer) width v) (off + instructionWidth off) := by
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
  have advances := retire_linked_at entry h site dec _ effect next
  refine ⟨⟨advances, (((KeepsRegs.refl s).set _ _).store (a.physical pointer) width v).set _ _⟩, ⟨?_, ?_⟩⟩
  · rw [storeStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact ((h.frame.next _).trans (patch_frame entry _ _ _ _ scope)
      ((KeepsRegs.refl _).store _ _ _)).pc _

theorem one_jump {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (dest : Address)
    (effect : (executeLeaf op).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (put (stage load.actualEntry off s) .nextPC dest)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s dest) ∧
      (jumpStep load.actualEntry off s dest).regs.get? .PC = some dest ∧
      CallFrame (origin := origin) a (jumpStep load.actualEntry off s dest) := by
  have advances := retire_linked_at entry h site dec dest effect (read_put _ _ _)
  exact ⟨⟨advances, (((KeepsRegs.refl s).set _ _).set _ _).set _ _⟩, read_put _ _ _,
    ((h.frame.next _).next _).pc _⟩

theorem one_skip {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (effect : (executeLeaf op).run (stage load.actualEntry off s) =
      .ok (.Retire_Success ()) (stage load.actualEntry off s)) :
    Runs a [observe (address load.actualEntry off) off s] s (skipStep load.actualEntry off s) ∧
      At (origin := origin) (a := a) load (skipStep load.actualEntry off s) (off + instructionWidth off) := by
  have advances := retire_linked_at entry h site dec _ effect (read_put _ _ _)
  refine ⟨⟨advances, ((KeepsRegs.refl s).set _ _).set _ _⟩, ⟨?_, ?_⟩⟩
  · rw [skipStep, read_put]
    simp only [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact (h.frame.next _).pc _

theorem word_seen {s : RAMMachine} {n : Nat} {v : Address} (h : HasWord s n v)
    (nonzero : n ≠ 0) : s.regs.get? (xreg n) = some (word n v) := by
  simpa only [HasWord, if_neg nonzero] using h

theorem word_set {s : RAMMachine} {base : Address} {off n : Nat} (h : WritesReg n) (v : Address) :
    HasWord (regStep base off s n v) n v := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ADDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v + sign_extend (m := 64) imm)) ∧
      At (origin := origin) (a := a) load (regStep load.actualEntry off s dst (v + sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact addi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem one_load8 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), false, 8))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 8)
    (allow : duringCall (xreg dst) ∨ a.initial.regs.get? (xreg dst) =
      some (word dst (mappedBytes (mapping a s) dest 8))) :
    let next := regStep load.actualEntry off s dst
      (mappedBytes (mapping a s) dest 8)
    Runs a [observe (address load.actualEntry off) off s] s next ∧
      At (origin := origin) (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ allow
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  subst dest
  exact load_word entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem address_aligned {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    (off : Nat) (even : off % 2 = 0) :
    Sail.BitVec.access (address load.actualEntry off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have aligned := entry.alignment
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem one_jal {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off dest : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (imm : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .JAL (imm, r 0))
    (target : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry dest)
    (even : dest % 2 = 0) :
    Runs a [observe (address load.actualEntry off) off s] s
      (jumpStep load.actualEntry off s (address load.actualEntry dest)) ∧
    At (origin := origin) (a := a) load (jumpStep load.actualEntry off s (address load.actualEntry dest)) dest := by
  let staged := stage load.actualEntry off s
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have compressed := (entry.controls staged f).2.1
  have pc : staged.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have align := target.symm ▸ address_aligned entry dest even
  have ex := jump staged _ _ imm pc (read_put _ _ _) align compressed
  rw [target] at ex
  obtain ⟨run, p, f⟩ := one_jump entry h site dec (address load.actualEntry dest) (by unfold executeLeaf; rw [encoding]; exact ex)
  exact ⟨run, ⟨p, f⟩⟩

theorem one_return {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (link : s.regs.get? .x1 = some (continuation load))
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .JALR (0, r 1, r 0)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (jumpStep load.actualEntry off s (continuation load)) ∧
      (jumpStep load.actualEntry off s (continuation load)).regs.get? .PC = some (continuation load) ∧
      CallFrame (origin := origin) a (jumpStep load.actualEntry off s (continuation load)) := by
  let staged := stage load.actualEntry off s
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have live := entry.controls staged f
  have atLink : staged.regs.get? .x1 = some (continuation load) := by
    exact (read_put_other _ _ _ _ (by decide)).trans link
  have effect := run_link_return staged (continuation load) _ atLink (read_put _ _ _) (entry.located.returning ▸ entry.returnAligned : Sail.BitVec.access (continuation load) 0 = 0#1) live.2.1 live.2.2
  exact one_jump entry h site dec (continuation load) (by unfold executeLeaf; rw [encoding]; exact effect)

theorem one_store8 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off base src : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 8))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 8) (align : dest.toNat % 8 = 0) :
    let t := storeStep load.actualEntry off s (a.physical dest) 8 (value.setWidth (8*8))
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dec dest 8 _ scope
  unfold executeLeaf
  rw [encoding]
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have ex := store8 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope) (addr.symm ▸ align)
  rw [addr] at ex
  exact ex

theorem one_add {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .ADD)) :
    let t := regStep load.actualEntry off s dst (x+y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact addReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem one_branch {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (cond : Condition) (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), cond.op))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if cond.holds x y then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if cond.holds x y then target else off + instructionWidth off
    Runs a [observe (address load.actualEntry off) off s] s t ∧ At (origin := origin) (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have compressed := (entry.controls st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := branch_effect st _ _ _ _ imm _ _ cond pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : cond.holds x y
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site dec _ (by unfold executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site dec (by unfold executeLeaf; rw [encoding]; exact effect)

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

end Quic.OnClientHello.RISCV64
