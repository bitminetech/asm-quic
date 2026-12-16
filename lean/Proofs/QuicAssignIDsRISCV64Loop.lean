import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Image

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

def loopTrace (base : Baseline.Address) (b : Layout) : Nat → List Flag → List Access
  | 0, _ => [plain base 28 4] ++ exitTrace base
  | n+1, links =>
    let prefixEvents := [plain base 28 4] ++ locateTrace base b ++ scanTrace base b links ++ [plain base 64 2]
    match oldestFirst links with
    | [] => prefixEvents ++ exitTrace base
    | slot :: _ => prefixEvents ++ commitTrace base b slot ++ loopTrace base b n (clear slot links)

structure LoopMemory (s : Guest) (m : RAMMachine) (links : List Flag) : Prop where
  head : liveWord s m (address s.layout.conn headOffset) = linkWord links.head?
  image : ScanImage s m links

theorem LoopMemory.ofMem {s : Guest} {m t : RAMMachine} {links : List Flag}
    (h : LoopMemory s m links) (same : t.mem = m.mem) : LoopMemory s t links :=
  ⟨(liveWord_mem same _).trans h.head, scanImage_mem same h.image⟩

theorem runLoop {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (opened credit : Nat) (links : List Flag)
    (creditBound : opened + credit = s.input.peerLimit.val)
    (unique : (links.map Prod.fst).Nodup)
    (slots : ∀ row ∈ links, row.1 < s.layout.streamCount)
    (domains : Domains (key l s) links)
    (fr : ResidentFrame s.footprint s.machine m)
    (pc : m.regs.get? .PC = some (address l.actualEntry 28))
    (regs : LoopRegs m s.layout s.input.server opened s.input.peerLimit.val)
    (image : LoopMemory s m links) :
    ∃ t, Executes (loopTrace l.actualEntry s.layout credit links) m t ∧
      ResidentFrame s.footprint s.machine t ∧
      t.regs.get? .PC = some (returnPC l) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (assignSlots s ((oldestFirst links).take credit) opened m).mem := by
  induction credit generalizing m opened links with
  | zero =>
    let a := jump l.actualEntry m 84
    have stop : s.input.peerLimit.val ≤ opened := by omega
    have wa : Executes [plain l.actualEntry 28 4] m a := by
      simpa [stop] using guard e fr pc regs (by omega)
    obtain ⟨t, wt, ft, pt, status, mt⟩ := finish e (jumpFrame fr 84) (by id_regs)
    exact ⟨t, append wa wt, ft, pt, status, mt⟩
  | succ credit ih =>
    let a := jump l.actualEntry m 32
    have more : ¬ s.input.peerLimit.val ≤ opened := by omega
    have wa : Executes [plain l.actualEntry 28 4] m a := by
      simpa [more] using guard e fr pc regs (by omega)
    have fa : ResidentFrame s.footprint s.machine a := jumpFrame fr 32
    have ra : LoopRegs a s.layout s.input.server opened s.input.peerLimit.val := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := regs
      constructor <;> id_regs
    let b := update l.actualEntry a 32 4 .x16 (linkWord links.head?)
    let c := update l.actualEntry b 36 2 .x10 0
    have wc : Executes (locateTrace l.actualEntry s.layout) a c :=
      locate e fa (by id_regs) ra links.head? image.head
    have fb : ResidentFrame s.footprint s.machine b := updateFrame fa .x16 _ (by simp [ScratchRegister])
    have fc : ResidentFrame s.footprint s.machine c := updateFrame fb .x10 _ (by simp [ScratchRegister])
    have rc : LoopRegs c s.layout s.input.server opened s.input.peerLimit.val := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := regs
      constructor <;> id_regs
    obtain ⟨d, wd, pd, chosen, fd, md, rd⟩ := scanList e fc (by id_regs) rc links none slots domains
      (by id_regs) (by id_regs) (scanImage_mem (show c.mem = m.mem from rfl) image.image)
    have md' : d.mem = m.mem := md
    rw [scan_oldest] at chosen
    cases order : oldestFirst links with
    | nil =>
      have no : d.regs.get? .x10 = some 0 := by simpa [order, Option.or, selectedAddress] using chosen
      have we : Executes [plain l.actualEntry 64 2] d (jump l.actualEntry d 84) := by
        simpa using selectResult e fd pd 0 no
      obtain ⟨t, wt, ft, pt, status, mt⟩ := finish e (jumpFrame fd 84) (by id_regs)
      refine ⟨t, ?_, ft, pt, status, ?_⟩
      · simpa [loopTrace, order, List.append_assoc] using append wa (append wc (append wd (append we wt)))
      · simpa [order, assignSlots] using mt.trans md'
    | cons slot rest =>
      have member : (slot,true) ∈ links := pendingMem (by simp [order])
      have hs := slots (slot,true) member
      have ptr : d.regs.get? .x10 = some (s.layout.stream slot) := by
        simpa [order, Option.or, selectedAddress] using chosen
      have nonzero : s.layout.stream slot ≠ (0#64) := streamNonzero e.wellFormed hs
      let q := jump l.actualEntry d 66
      have we : Executes [plain l.actualEntry 64 2] d q := by
        have run := selectResult e fd pd _ ptr
        split at run
        · rename_i eq
          exact False.elim (nonzero eq)
        · exact run
      have fq : ResidentFrame s.footprint s.machine q := jumpFrame fd 66
      have rq : LoopRegs q s.layout s.input.server opened s.input.peerLimit.val := by
        obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := rd
        constructor <;> id_regs
      have write := domains.pending slot member
      obtain ⟨n, wn, pn, fn, rn, mn⟩ := committed e fq slot opened (by id_regs) (by id_regs) rq write
      let id := assignedWord s.input.server opened
      have mq : q.mem = m.mem := md
      have limit : s.input.peerLimit.val ≤ 2^60 := e.wellFormed.valid.1
      have imageN : LoopMemory s n (clear slot links) := by
        have pair : LoopMemory s (applyPair s q slot id (opened+1)) (clear slot links) := by
          constructor
          · rw [readPairConn e q hs (by decide : headOffset + 8 ≤ connectionSize) (.inr (by decide))
              _ _ write, clear_only_bits]
            exact (image.ofMem mq).head
          · exact clearImage e q links hs slots (idNotNone (by omega : opened < 2^60) _)
              _ (image.ofMem mq).image write
        exact pair.ofMem mn
      have newOrder := clear_oldest_reduces order (oldestNodup unique)
      obtain ⟨t, wt, ft, pt, status, mt⟩ := ih n (opened+1) (clear slot links) (by omega) (by simpa using unique)
        (fun row hr => by
          obtain ⟨original, belongs, eq, _⟩ := clearMem hr
          exact eq ▸ slots original belongs)
        (domains.clear slot) fn pn rn imageN
      refine ⟨t, ?_, ft, pt, status, ?_⟩
      · simpa [loopTrace, order, List.append_assoc] using append wa (append wc (append wd (append we (append wn wt))))
      · rw [mt, newOrder, List.take_succ_cons]
        change (assignSlots s (rest.take credit) (opened+1) n).mem =
          (assignSlots s (rest.take credit) (opened+1) (applyPair s m slot id (opened+1))).mem
        have mPair : n.mem = (applyPair s m slot id (opened+1)).mem :=
          mn.trans (applyPair_mem mq slot id (opened+1))
        exact assignSlots_mem mPair _ _

end Quic.AssignIDs.RISCV64
