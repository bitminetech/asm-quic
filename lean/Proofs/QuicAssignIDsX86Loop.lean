import Proofs.QuicAssignIDsX86Commit

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.StreamCredit.X86_64 (readWordOther)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def loopTrace (base stack : Address) (b : Layout) : Nat → List Flag → List Access
  | 0, _ => guardTrace base b ++ exitTrace base stack
  | n+1, links =>
    let prefixEvents := guardTrace base b ++ locatorTrace base b ++ scanTrace base b links ++
      [idle base 17 3, idle base 18 2]
    match oldestFirst links with
    | [] => prefixEvents ++ exitTrace base stack
    | slot :: _ => prefixEvents ++ commitTrace base b slot ++ loopTrace base stack b n (clear slot links)

structure LoopMemory (b : Layout) (m : Mem) (stack ret : Address)
    (server : Bool) (ceiling : Nat) (links : List Flag) : Prop where
  resume : m.readSize .q stack = ret
  role : m.readSize .q (address b.conn roleOffset) = enabled server
  peer : m.readSize .q (address b.conn peerLimitOffset) = BitVec.ofNat 64 ceiling
  head : m.readSize .q (address b.conn headOffset) = linkWord links.head?
  image : FlagImage b m links

theorem LoopRegs.scanFrame {b : Layout} {s t : Cpu} {count : Nat}
    (regs : LoopRegs s b count) (f : ScanFrame s t) : LoopRegs t b count :=
  ⟨(f.registers .rsi (by decide) (by decide) (by decide)).trans regs.conn,
    (f.registers .rdi (by decide) (by decide) (by decide)).trans regs.table,
    (f.registers .rcx (by decide) (by decide) (by decide)).trans regs.opened⟩

theorem guardWords {opened limit : Nat} (ho : opened ≤ limit) (hl : limit ≤ 2^60) :
    (BitVec.ofNat 64 limit ≤ BitVec.ofNat 64 opened) ↔ limit ≤ opened := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show opened < 2^64 by omega), Nat.mod_eq_of_lt (show limit < 2^64 by omega)]

theorem runLoop {base stop stack : Address} {b : Layout} {input : Input}
    (wf : WellFormed b input) (countApart : CodeApart base b.openedWord)
    (idApart : ∀ i < b.streamCount, CodeApart base (b.idWord i))
    (stackApart : ∀ q, Fits b.stateRegion q 8 → ∀ i < 8, ∀ j < 8, address stack i ≠ address q j)
    (code : ∀ i : Fin offsets.length, canonical (atSite base i) = true)
    (retCanonical : canonical stop = true)
    (s : Cpu) (opened credit : Nat) (server : Bool) (links : List Flag)
    (creditBound : opened + credit ≤ 2^60)
    (unique : (links.map Prod.fst).Nodup)
    (slots : ∀ row ∈ links, row.1 < b.streamCount)
    (ready : Ready base stop s) (pc : s.rip = site base 4)
    (atStack : s.regs.rsp = stack)
    (regs : LoopRegs s b opened)
    (image : LoopMemory b s.mem stack stop server (opened+credit) links) :
    ∃ t, Walk base stop (loopTrace base stack b credit links) s t ∧ t.rip = stop ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = stack + 8 ∧
      t.mem = assignSlots b server ((oldestFirst links).take credit) opened s.mem := by
  induction credit generalizing s opened links with
  | zero =>
    obtain ⟨a, wa, ra, pa, ma, aa⟩ := guard ready pc (code ⟨25, by decide⟩)
      regs.conn regs.opened image.peer
    rw [if_pos (by simpa using (BitVec.le_refl (BitVec.ofNat 64 opened)))] at pa
    have sp : a.regs.rsp = stack := (congrArg Regs.rsp aa).trans atStack
    have ret : a.mem.readSize .q a.regs.rsp = stop := by rw [sp, ma]; exact image.resume
    obtain ⟨t, wt, atRet, status, stackT, mem, live⟩ := finish ra pa ret retCanonical
    rw [sp] at wt stackT
    exact ⟨t, wa.append wt, atRet, live, status, stackT, mem.trans ma⟩
  | succ credit ih =>
    obtain ⟨a, wa, ra, pa, ma, aa⟩ := guard ready pc (code ⟨25, by decide⟩)
      regs.conn regs.opened image.peer
    have more : ¬ BitVec.ofNat 64 (opened+(credit+1)) ≤ BitVec.ofNat 64 opened := by
      rw [guardWords (by omega) creditBound]
      omega
    rw [if_neg more] at pa
    have regsA : LoopRegs a b opened := ⟨(congrArg Regs.rsi aa).trans regs.conn,
      (congrArg Regs.rdi aa).trans regs.table, (congrArg Regs.rcx aa).trans regs.opened⟩
    have imageA : LoopMemory b a.mem stack stop server _ links := ma.symm ▸ image
    obtain ⟨c, wc, rc, pc, cursor, selected, fc⟩ := locator ra pa regsA.conn links imageA.head
    have regsC := regsA.scanFrame fc
    have imageC : LoopMemory b c.mem stack stop server _ links := fc.memory.symm ▸ imageA
    obtain ⟨d, wd, rd, pd, chosen, fd⟩ := scanList wf rc pc code regsC.table links none slots cursor selected imageC.image
    obtain ⟨e, we, re, pe, selected', fe⟩ := selectResult rd pd (code ⟨25, by decide⟩)
    have frame := fc.trans (fd.trans fe)
    have regsE := regsA.scanFrame frame
    have sp : e.regs.rsp = stack :=
      (frame.registers .rsp (by decide) (by decide) (by decide)).trans ((congrArg Regs.rsp aa).trans atStack)
    have imageE : LoopMemory b e.mem stack stop server _ links := frame.memory.symm ▸ imageA
    have walk := wa.append (wc.append (wd.append we))
    rw [scan_oldest] at chosen
    cases order : oldestFirst links with
    | nil =>
      have none : d.regs.r8 = 0 := by simpa [order, Option.or, selectedAddress] using chosen
      rw [if_pos none] at pe
      have ret : e.mem.readSize .q e.regs.rsp = stop := by rw [sp]; exact imageE.resume
      obtain ⟨t, wt, atRet, status, stackT, mem, live⟩ := finish re pe ret retCanonical
      rw [sp] at wt stackT
      refine ⟨t, ?_, atRet, live, status, stackT, ?_⟩
      · simpa [loopTrace, order, List.append_assoc] using walk.append wt
      · simpa [order, assignSlots] using mem.trans (frame.memory.trans ma)
    | cons slot rest =>
      have member : (slot,true) ∈ links := pendingMem (by simp [order])
      have hs := slots (slot,true) member
      have someSlot : d.regs.r8 = b.stream slot := by simpa [order, Option.or, selectedAddress] using chosen
      have nonzero : d.regs.r8 ≠ 0 := someSlot ▸ streamNonzero wf hs
      rw [if_neg nonzero] at pe
      obtain ⟨next, wn, rn, pn, regsNext, memNext, stackNext⟩ :=
        committed re pe regsE slot server ((congrArg Regs.r8 selected').trans someSlot) imageE.role
          (idApart slot hs) countApart (code ⟨4, by decide⟩)
      have nextImage : LoopMemory b next.mem stack stop server (opened+1+credit) (clear slot links) := by
        rw [memNext]
        constructor
        · unfold applyPair
          rw [readWordOther _ b.openedWord stack _ (stackApart _ (fitsConn wf
            (by decide : openedOffset + 8 ≤ connectionSize))),
            readWordOther _ (b.idWord slot) stack _ (stackApart _ (fitsStream wf hs
              (by decide : idOffset + 8 ≤ streamSize)))]
          exact imageE.resume
        · rw [readPairConn wf e.mem hs (by decide : roleOffset + 8 ≤ connectionSize) (.inl (by decide))]
          exact imageE.role
        · rw [readPairConn wf e.mem hs (by decide : peerLimitOffset + 8 ≤ connectionSize) (.inl (by decide))]
          simpa only [show opened+1+credit = opened+(credit+1) by omega] using imageE.peer
        · rw [readPairConn wf e.mem hs (by decide : headOffset + 8 ≤ connectionSize) (.inr (by decide)), clear_only_bits]
          exact imageE.head
        · exact clearImage wf e.mem links hs slots (idNotNone (by omega) server) _ imageE.image
      have newOrder := clear_oldest_reduces order (oldestNodup unique)
      obtain ⟨t, wt, atRet, live, status, stackT, memT⟩ := ih next (opened+1) (clear slot links)
        (by omega) (by simpa using unique)
        (fun row hr => by
          obtain ⟨original, belongs, eq, _⟩ := clearMem hr
          exact eq ▸ slots original belongs)
        rn pn (stackNext.trans sp) regsNext nextImage
      refine ⟨t, ?_, atRet, live, status, stackT, ?_⟩
      · simpa [loopTrace, order, List.append_assoc] using walk.append (wn.append wt)
      · rw [memT, newOrder, memNext, frame.memory, ma, List.take_succ_cons]
        rfl

end Quic.AssignIDs.X86_64
