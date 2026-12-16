import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Scan
import Proofs.QuicAssignIDsWords

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def afterStore (base : Baseline.Address) (s : Guest) (m : RAMMachine)
    (i n : Nat) (p v : Word) : RAMMachine :=
  retired (patchWord (staged base m i n) (s.physicalAt p) v) (address base (i+n))

theorem storeFrame {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (i n : Nat) (p v : Word)
    (which : p ∈ writeAddresses (key l s)) :
    ResidentFrame s.footprint s.machine (afterStore l.actualEntry s m i n p v) :=
  resident_trans (patchFrame e (afterStaging fr) p v which)
    (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem patch_mem {m t : RAMMachine} (h : m.mem = t.mem) (p v : Word) :
    (patchWord m p v).mem = (patchWord t p v).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing m t with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.foldl_cons]
    exact ih (by simp only [patchRAM, h])

def applyPair (s : Guest) (m : RAMMachine) (slot : Nat) (value : Word) (count : Nat) : RAMMachine :=
  patchWord (patchWord m (s.physicalAt (s.layout.idWord slot)) value)
    (s.physicalAt s.layout.openedWord) (BitVec.ofNat 64 count)

theorem applyPair_mem {s : Guest} {m t : RAMMachine} (h : m.mem = t.mem) (slot : Nat)
    (value : Word) (count : Nat) :
    (applyPair s m slot value count).mem = (applyPair s t slot value count).mem :=
  patch_mem (patch_mem h _ _) _ _

def commitTrace (base : Baseline.Address) (b : Layout) (slot : Nat) : List Access :=
  [plain base 66 4, plain base 70 4, writeAt base 74 4 (b.idWord slot),
    plain base 78 2, writeAt base 80 2 b.openedWord, plain base 82 2]

theorem committed {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m) (slot opened : Nat)
    (pc : m.regs.get? .PC = some (address l.actualEntry 66))
    (ptr : m.regs.get? .x10 = some (s.layout.stream slot))
    (regs : LoopRegs m s.layout s.input.server opened s.input.peerLimit.val)
    (writable : s.layout.idWord slot ∈ writeAddresses (key l s)) :
    ∃ t, Executes (commitTrace l.actualEntry s.layout slot) m t ∧
      t.regs.get? .PC = some (address l.actualEntry 28) ∧
      ResidentFrame s.footprint s.machine t ∧
      LoopRegs t s.layout s.input.server (opened+1) s.input.peerLimit.val ∧
      t.mem = (applyPair s m slot
        (BitVec.ofNat 64 (4 * opened + if s.input.server then 1 else 0)) (opened+1)).mem := by
  let base := l.actualEntry
  let shifted := BitVec.ofNat 64 opened <<< 2
  let id := BitVec.ofNat 64 (4 * opened + if s.input.server then 1 else 0)
  let a := update base m 66 4 .x5 shifted
  let b := update base a 70 4 .x5 id
  let c := afterStore base s b 74 4 (s.layout.idWord slot) id
  let d := update base c 78 2 .x13 (BitVec.ofNat 64 (opened+1))
  let t := afterStore base s d 80 2 s.layout.openedWord (BitVec.ofNat 64 (opened+1))
  let q := jump base t 28
  obtain ⟨biased, table, count, peer, role, stride, sentinel⟩ := regs
  have wa : Executes [plain base 66 4] m a := by
    apply step_value e fr 66 4 (by decide) (by decide) pc _ rfl .x5 _ (by decide)
    · exact observedPlain pc (fun _ => rfl)
    · have readN : (rX_bits (r 13)).run (staged l.actualEntry m 66 4) = .ok
         (BitVec.ofNat 64 opened) (staged l.actualEntry m 66 4) :=
        read13 (read_staged count (by decide))
      simp only [scalar, execute_SHIFTIOP, run_bind, readN, run_pure, RETIRE_SUCCESS]
      rfl
  have fa : ResidentFrame s.footprint s.machine a := updateFrame fr .x5 _ (by simp [ScratchRegister])
  have pa : a.regs.get? .PC = some (address base 70) := by id_regs
  have wb : Executes [plain base 70 4] a b := by
    apply step_value e fa 70 4 (by decide) (by decide) pa _ rfl .x5 _ (by decide)
    · exact observedPlain pa (fun _ => rfl)
    · let x := staged l.actualEntry a 70 4
      have rd : (rX_bits (r 5)).run x = .ok shifted x :=
        read5 (read_staged (show a.regs.get? .x5 = _ by id_regs) (by decide))
      have rr : (rX_bits (r 15)).run x = .ok (enabled s.input.server) x :=
        read15 (read_staged (show a.regs.get? .x15 = _ by id_regs) (by decide))
      change (execute_RTYPE (r 15) (r 5) (r 5) .OR).run x = _
      simp only [execute_RTYPE, run_bind, rd, rr, run_pure, RETIRE_SUCCESS]
      rw [show shifted ||| enabled s.input.server = id by
        rw [BitVec.or_comm]; exact idCalc _ _]
      rfl
  have fb : ResidentFrame s.footprint s.machine b := updateFrame fa .x5 _ (by simp [ScratchRegister])
  have pb : b.regs.get? .PC = some (address base 74) := by id_regs
  have pbPtr : b.regs.get? .x10 = some (s.layout.stream slot) := by id_regs
  have pbVal : b.regs.get? .x5 = some id := by id_regs
  have wc : Executes [writeAt base 74 4 (s.layout.idWord slot)] b c :=
    storeStep e fb 74 4 (by decide) (by decide) pb (r 5) (r 10) 32 _ _ _ rfl writable rfl
      (read10 pbPtr) (read10 (read_staged pbPtr (by decide))) (read5 (read_staged pbVal (by decide)))
  have fc : ResidentFrame s.footprint s.machine c := storeFrame e fb 74 4 _ _ writable
  have pc' : c.regs.get? .PC = some (address base 78) := by unfold c afterStore; id_regs
  have wd : Executes [plain base 78 2] c d := by
    apply step_value e fc 78 2 (by decide) (by decide) pc' _ rfl .x13 _ (by decide)
    · exact observedPlain pc' (fun _ => rfl)
    · have rd : (rX_bits (r 13)).run (staged l.actualEntry c 78 2) = .ok
          (BitVec.ofNat 64 opened) (staged l.actualEntry c 78 2) :=
        read13 (read_staged (show c.regs.get? .x13 = _ by unfold c afterStore; id_regs) (by decide))
      simp only [scalar, execute_ITYPE, run_bind, rd, run_pure, RETIRE_SUCCESS]
      rw [show BitVec.ofNat 64 opened + sign_extend (m := 64) (1 : BitVec 12) =
          BitVec.ofNat 64 (opened+1) from (BitVec.ofNat_add opened 1).symm]
      rfl
  have fd : ResidentFrame s.footprint s.machine d := updateFrame fc .x13 _ (by simp [ScratchRegister])
  have pd : d.regs.get? .PC = some (address base 80) := by id_regs
  have pdPtr : d.regs.get? .x11 = some (address s.layout.conn 2048) := by unfold d c afterStore; id_regs
  have pdVal : d.regs.get? .x13 = some (BitVec.ofNat 64 (opened+1)) := by id_regs
  have canWrite : s.layout.openedWord ∈ writeAddresses (key l s) := List.mem_cons_self
  have wt : Executes [writeAt base 80 2 s.layout.openedWord] d t :=
    storeStep e fd 80 2 (by decide) (by decide) pd (r 13) (r 11) 104 _ _ _
      (address_add s.layout.conn 2048 104) canWrite rfl
      (read11 pdPtr) (read11 (read_staged pdPtr (by decide))) (read13 (read_staged pdVal (by decide)))
  have ft : ResidentFrame s.footprint s.machine t := storeFrame e fd 80 2 _ _ canWrite
  have pt : t.regs.get? .PC = some (address base 82) := by unfold t afterStore; id_regs
  have wq : Executes [plain base 82 2] t q :=
    jumpStep e ft 82 28 2 (by decide) (by decide) (by decide) pt (-54) (jumpTarget _ _ _ _ (by decide)) rfl
  refine ⟨q, append wa (append wb (append wc (append wd (append wt wq)))), by id_regs, jumpFrame ft 28, ?_, ?_⟩
  · constructor <;> unfold q t d c afterStore <;> id_regs
  · exact patch_mem (patch_mem rfl _ _) _ _

end Quic.AssignIDs.RISCV64
