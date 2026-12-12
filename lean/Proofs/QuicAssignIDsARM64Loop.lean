import Proofs.QuicAssignIDsARM64Memory

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
open Quic.StreamCredit.ARM64 (readable_write64 writable_write64)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def locatorTrace (base : Address) (b : Layout) : List Access :=
  [readAt base 9 (address b.conn headOffset), idle base 10]

def exitTrace (base : Address) : List Access := [idle base 27, idle base 28]

def guardTrace (base : Address) : List Access := [idle base 7, idle base 8]

def loopTrace (base : Address) (b : Layout) : Nat → List Flag → List Access
  | 0, _ => guardTrace base ++ exitTrace base
  | n+1, links =>
    let past := guardTrace base ++ locatorTrace base b ++ scanTrace base b links ++ [idle base 20]
    match oldestFirst links with
    | [] => past ++ exitTrace base
    | slot :: _ => past ++ commitTrace base b slot ++ loopTrace base b n (clear slot links)

def assignedWord (server : Bool) (count : Nat) : Word :=
  BitVec.ofNat 64 (4 * count + if server then 1 else 0)

def assignSlots (b : Layout) (server : Bool) : List Nat → Nat → Memory → Memory
  | [], _, m => m
  | slot :: rest, count, m =>
    assignSlots b server rest (count+1) (applyPair b m slot (assignedWord server count) (count+1))

structure LoopPermissions (b : Layout) (m : Memory) (links : List Flag) : Prop where
  head : m.canRead (address b.conn headOffset) 8 = true
  role : m.canRead (address b.conn roleOffset) 8 = true
  count : m.canWrite b.openedWord 8 = true
  idRead : ∀ row ∈ links, m.canRead (b.idWord row.1) 8 = true
  nextRead : ∀ row ∈ links, m.canRead (address (b.stream row.1) nextOffset) 8 = true
  idWrite : ∀ slot, (slot,true) ∈ links → m.canWrite (b.idWord slot) 8 = true

theorem LoopPermissions.same {b : Layout} {s t : Memory} {links : List Flag}
    (h : LoopPermissions b s links) (eq : t = s) : LoopPermissions b t links := eq.symm ▸ h

theorem LoopPermissions.applyPair {b : Layout} {m : Memory} {links : List Flag}
    (h : LoopPermissions b m links) (slot : Nat) (value : Word) (count : Nat) :
    LoopPermissions b (ARM64.applyPair b m slot value count) (clear slot links) := by
  constructor
  · exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ h.head)
  · exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ h.role)
  · simpa only [ARM64.applyPair, writable_write64] using h.count
  · intro row mem
    obtain ⟨entry, belongs, eq, _⟩ := clearMem mem
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ (eq ▸ h.idRead entry belongs))
  · intro row mem
    obtain ⟨entry, belongs, eq, _⟩ := clearMem mem
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ (eq ▸ h.nextRead entry belongs))
  · intro n mem
    obtain ⟨⟨slot, bit⟩, belongs, eq, pending⟩ := clearMem mem
    have hb : bit = true := pending rfl
    change slot = n at eq
    subst bit
    subst slot
    simpa only [ARM64.applyPair, writable_write64] using h.idWrite n belongs

structure LoopMemory (b : Layout) (m : Memory) (server : Bool) (links : List Flag) : Prop where
  reads : LoopPermissions b m links
  role : m.read64 (address b.conn roleOffset) = enabled server
  head : m.read64 (address b.conn headOffset) = linkWord links.head?
  image : FlagImage b m links

theorem guardWords {opened limit : Nat} (ho : opened ≤ limit) (hl : limit ≤ 2^60) :
    (BitVec.ofNat 64 limit ≤ BitVec.ofNat 64 opened) ↔ limit ≤ opened := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show opened < 2^64 by omega), Nat.mod_eq_of_lt (show limit < 2^64 by omega)]

theorem runLoop {base stop : Address} {b : Layout} {input : Input}
    (wf : WellFormed b input) (countApart : CodeApart base b.openedWord)
    (idApart : ∀ i < b.streamCount, CodeApart base (b.idWord i))
    (s : Machine) (opened credit : Nat) (server : Bool) (links : List Flag)
    (creditBound : opened + credit ≤ 2^60)
    (unique : (links.map Prod.fst).Nodup)
    (slots : ∀ row ∈ links, row.1 < b.streamCount)
    (ready : Ready base stop s) (pc : s.pc = site base 7)
    (link : s.readReg64 .lr = stop)
    (regs : RunRegisters s b opened (opened+credit))
    (image : LoopMemory b s.mem server links) :
    ∃ t, Walk base stop (loopTrace base b credit links) s t ∧ t.pc = stop ∧
      t.status = .Running ∧ reg t 0 = 0 ∧ preserved s t ∧
      t.mem = assignSlots b server ((oldestFirst links).take credit) opened s.mem := by
  induction credit generalizing s opened links with
  | zero =>
    obtain ⟨a, wa, ra, pa, fa⟩ := stepGuard ready pc
    have taken : reg s 4 ≤ reg s 3 := by
      rw [regs.limit, regs.count, Nat.add_zero]
      exact BitVec.le_refl _
    rw [if_pos taken] at pa
    obtain ⟨t, wt, atRet, live, status, mem, keep⟩ := stepExit ra pa
      ((keptLink fa.kept).trans link)
    exact ⟨t, wa.append wt, atRet, live, status, keptTrans fa.kept keep, mem.trans fa.memory⟩
  | succ credit ih =>
    obtain ⟨a, wa, ra, pa, fa⟩ := stepGuard ready pc
    have more : ¬ reg s 4 ≤ reg s 3 := by
      rw [regs.limit, regs.count, guardWords (by omega) creditBound]
      omega
    rw [if_neg more] at pa
    have ra' := regs.scanFrame fa
    have imageA : LoopMemory b a.mem server links := fa.memory.symm ▸ image
    obtain ⟨c, wc, rc, pc, cursor, selected, fc⟩ := stepInitialScan ra pa ra'.conn
      imageA.reads.head imageA.head
    have imageC : LoopMemory b c.mem server links := fc.memory.symm ▸ imageA
    have regsC := ra'.scanFrame fc
    obtain ⟨d, wd, rd, pd, chosen, fd⟩ := scanList wf rc pc regsC links none slots cursor
      selected imageC.reads.idRead imageC.reads.nextRead imageC.image
    obtain ⟨e, we, re, pe, selected', fe⟩ := stepResult rd pd
    have frame := fa.trans (fc.trans (fd.trans fe))
    have imageE : LoopMemory b e.mem server links := frame.memory.symm ▸ image
    have walkSoFar := wa.append (wc.append (wd.append we))
    rw [scan_oldest] at chosen
    cases order : oldestFirst links with
    | nil =>
      have none : reg d 7 = 0 := by simpa [order, Option.or, selectedAddress] using chosen
      rw [if_pos none] at pe
      obtain ⟨t, wt, atRet, live, status, mem, keep⟩ := stepExit re pe
        ((keptLink frame.kept).trans link)
      refine ⟨t, ?_, atRet, live, status, keptTrans frame.kept keep, ?_⟩
      · simpa [loopTrace, order, guardTrace, locatorTrace, exitTrace, List.append_assoc] using walkSoFar.append wt
      · simpa [order, assignSlots] using mem.trans frame.memory
    | cons slot rest =>
      have member : (slot,true) ∈ links := pendingMem (by simp [order])
      have hs := slots (slot,true) member
      have someSlot : reg d 7 = b.stream slot := by
        simpa [order, Option.or, selectedAddress] using chosen
      have nonzero : reg d 7 ≠ 0 := someSlot ▸ streamNonzero wf hs
      rw [if_neg nonzero] at pe
      obtain ⟨next, wn, rn, pn, regsNext, memNext, keepNext⟩ :=
        commit re pe (regs.scanFrame frame) (selected'.trans someSlot) imageE.reads.role
          imageE.role (imageE.reads.idWrite slot member) imageE.reads.count (idApart slot hs) countApart
      have newOrder := clear_oldest_reduces order (oldestNodup unique)
      have newMem : next.mem = applyPair b e.mem slot (assignedWord server opened) (opened+1) := by
        rw [memNext, idCalc]
        rfl
      have trueMem : LoopMemory b next.mem server (clear slot links) := by
        rw [newMem]
        refine ⟨imageE.reads.applyPair _ _ _, ?_, ?_, ?_⟩
        · rw [readPairConn wf e.mem hs (by decide : roleOffset + 8 ≤ connectionSize) (.inl (by decide))]
          exact imageE.role
        · rw [readPairConn wf e.mem hs (by decide : headOffset + 8 ≤ connectionSize) (.inr (by decide)),
            clear_only_bits]
          exact imageE.head
        · exact clearImage wf e.mem links hs slots (idNotNone (by omega) server) _ imageE.image
      have nextRegs : RunRegisters next b (opened+1) (opened+1+credit) := by
        simpa only [show opened + (credit+1) = opened+1+credit by omega] using regsNext
      have keep := keptTrans frame.kept keepNext
      obtain ⟨t, wt, atRet, live, status, keepT, memT⟩ := ih next (opened+1) (clear slot links)
        (by omega) (by simpa using unique)
        (fun row hr => by
          obtain ⟨original, belongs, eq, _⟩ := clearMem hr
          exact eq ▸ slots original belongs)
        rn pn ((keptLink keep).trans link) nextRegs trueMem
      refine ⟨t, ?_, atRet, live, status, keptTrans keep keepT, ?_⟩
      · simpa [loopTrace, order, guardTrace, locatorTrace, List.append_assoc] using walkSoFar.append (wn.append wt)
      · rw [memT, newOrder, newMem, frame.memory, List.take_succ_cons]
        rfl

end Quic.AssignIDs.ARM64
