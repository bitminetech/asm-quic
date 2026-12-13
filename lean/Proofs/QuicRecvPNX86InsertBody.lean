import Proofs.QuicRecvPNX86Body

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def prepareInsertEvents (base sp : Address) (atEnd : Bool) : List Access :=
  if atEnd then [readWordEvent base 198 5 (addr sp 8)]
  else [readWordEvent base 191 5 (addr sp 16), instruction base 196 2]

theorem insertIndexPrepared {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (ready : ScanExit l g (i, 191) s) :
    ∃ es t, Fragment l s es [] t ∧ t.rip = addr l.actualEntry 203 ∧
      BodyReady g t ∧ t.mem = s.mem ∧ t.regs.rsi = BitVec.ofNat 64 i ∧
      t.regs.r12 = g.layout.space.base ∧ t.regs.r13 = machinePacket g ∧ es.length ≤ 2 ∧ es = prepareInsertEvents l.actualEntry (bodyStack g) false := by
  let t := move s .rsi (s.mem.readSize .q (s.regs.rsp + 16)) 5
  have first : Fragment l s [observe (row ⟨54, by decide⟩) s] [] t :=
    loadBody loaded ready.ready (i := ⟨54, by decide⟩) (dst := .rsi) (src := .rsp) (d := 16) (n := 5) rfl ready.pc
  have pc : t.rip = addr l.actualEntry 196 := offsetPC ready.pc rfl
  have target : addr t.rip 2 + (5 : Word) = addr l.actualEntry 203 := directPC pc rfl
  obtain ⟨tail, next⟩ := jumpTo loaded (ready.ready.transport (t := t) rfl rfl rfl)
    (i := ⟨55, by decide⟩) (d := 5) (n := 2) (off := 203) rfl pc target (by decide)
  refine ⟨_, _, first.append tail, rfl, next, rfl, ?_, ready.space, ready.packet, by simp, ?_⟩
  · change s.mem.readSize .q (s.regs.rsp + 16#64) = _
    rw [ready.stack]
    exact ready.index
  · simp only [prepareInsertEvents, Bool.false_eq_true, if_false]
    observe_word
    rw [ready.pc, pc, ready.stack]
    simp [addr]

theorem insertEndPrepared {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (ready : ScanExit l g (i, 198) s) :
    ∃ es t, Fragment l s es [] t ∧ t.rip = addr l.actualEntry 203 ∧
      BodyReady g t ∧ t.mem = s.mem ∧ t.regs.rsi = machineCount g ∧
      t.regs.r12 = g.layout.space.base ∧ t.regs.r13 = machinePacket g ∧ es.length ≤ 2 ∧ es = prepareInsertEvents l.actualEntry (bodyStack g) true := by
  let t := move s .rsi (s.mem.readSize .q (s.regs.rsp + 8)) 5
  have run : Fragment l s [observe (row ⟨56, by decide⟩) s] [] t :=
    loadBody loaded ready.ready (i := ⟨56, by decide⟩) (dst := .rsi) (src := .rsp) (d := 8) (n := 5) rfl ready.pc
  refine ⟨_, t, run, offsetPC ready.pc rfl, ready.ready.transport rfl rfl rfl,
    rfl, ?_, ready.space, ready.packet, by simp, ?_⟩
  · change s.mem.readSize .q (s.regs.rsp + 8#64) = _
    rw [ready.stack]
    exact ready.count
  · simp only [prepareInsertEvents, if_true]
    observe_word
    rw [ready.pc, ready.stack]
    simp [addr]

def insertArguments (g : Guest) (s : Cpu) : Cpu :=
  let a := storeWord s (addr (frame g.machine) 24) s.regs.rsi 5
  let b := storeWord a (addr (frame g.machine) 32) s.regs.r13 5
  let c := move b .rdi s.regs.r12 3
  let d := move c .rsi (addr (frame g.machine) 24) 5
  move d .rdx (addr (frame g.machine) 32) 5

def insertArgumentsEvents (base sp : Address) : List Access :=
  [writeWordEvent base 203 5 (addr sp 16), writeWordEvent base 208 5 (addr sp 24),
    instruction base 213 3, instruction base 216 5, instruction base 221 5]

theorem marshalInsert {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) (pc : s.rip = addr l.actualEntry 203)
    (space : s.regs.r12 = g.layout.space.base) (packet : s.regs.r13 = machinePacket g) :
    let t := insertArguments g s
    ∃ es, Fragment l s es [] t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 226 ∧
      t.regs.rdi = g.layout.space.base ∧ t.regs.rsi = addr (frame g.machine) 24 ∧
      t.regs.rdx = addr (frame g.machine) 32 ∧
      t.mem.readSize .q t.regs.rsi = s.regs.rsi ∧ t.mem.readSize .q t.regs.rdx = machinePacket g ∧ es.length = 5 ∧ es = insertArgumentsEvents l.actualEntry (bodyStack g) := by
  let a := storeWord s (addr (frame g.machine) 24) s.regs.rsi 5
  let b := storeWord a (addr (frame g.machine) 32) s.regs.r13 5
  let c := move b .rdi s.regs.r12 3
  let d := move c .rsi (addr (frame g.machine) 24) 5
  let t := insertArguments g s
  obtain ⟨f0, aReady⟩ := storeFrameAt loaded ready (i := ⟨57, by decide⟩) (disp := 16) rfl
    (by decide) rfl pc
  have aPC : a.rip = addr l.actualEntry 208 := offsetPC pc rfl
  obtain ⟨f1, bReady⟩ := storeFrameAt loaded aReady (i := ⟨58, by decide⟩) (disp := 24) rfl
    (by decide) rfl aPC
  have bPC : b.rip = addr l.actualEntry 213 := offsetPC aPC rfl
  have f2 : Fragment l b [observe (row ⟨59, by decide⟩) b] [] c :=
    moveBody loaded bReady (i := ⟨59, by decide⟩) rfl bPC
  have cReady : BodyReady g c := bReady.transport rfl rfl rfl
  have cPC : c.rip = addr l.actualEntry 216 := offsetPC bPC rfl
  have slot : c.regs.rsp + 16#64 = addr (frame g.machine) 24 := by
    rw [cReady.stack, bodyStack]
    exact address_add _ _ _
  have f3 : Fragment l c [observe (row ⟨60, by decide⟩) c] [] d := by
    have effect := leaBody loaded cReady (i := ⟨60, by decide⟩) rfl cPC
    change Fragment l c [_] [] (move c .rsi (c.regs.rsp + 16#64) 5) at effect
    rwa [slot] at effect
  have dReady : BodyReady g d := cReady.transport rfl rfl rfl
  have dPC : d.rip = addr l.actualEntry 221 := offsetPC cPC rfl
  have pn : d.regs.rsp + 24#64 = addr (frame g.machine) 32 := by
    rw [dReady.stack, bodyStack]
    exact address_add _ _ _
  have f4 : Fragment l d [observe (row ⟨61, by decide⟩) d] [] t := by
    have effect := leaBody loaded dReady (i := ⟨61, by decide⟩) rfl dPC
    change Fragment l d [_] [] (move d .rdx (d.regs.rsp + 24#64) 5) at effect
    rwa [pn] at effect
  refine ⟨_, (((f0.append f1).append f2).append f3).append f4, dReady.transport rfl rfl rfl,
    offsetPC dPC rfl, space, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · change (a.mem.writeSize .q (addr (frame g.machine) 32) s.regs.r13).readSize .q (addr (frame g.machine) 24) = _
    rw [wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide))]
    exact wordOn _ _ _
  · change (a.mem.writeSize .q (addr (frame g.machine) 32) s.regs.r13).readSize .q (addr (frame g.machine) 32) = _
    rw [wordOn, packet]
  · unfold insertArgumentsEvents
    observe_word
    rw [pc, aPC, bPC, cPC, dPC]
    simp [addr, storeWord, ready.stack]

def insertLinked (g : Guest) {os : OS} (l : Load os.profile) (s : Cpu) : Cpu :=
  callEntered (insertArguments g s) (Linked.insertEntry l)

def insertCallEvents {os : OS} (l : Load os.profile) (g : Guest) (s : Cpu) : List Access :=
  insertArgumentsEvents l.actualEntry (bodyStack g) ++ [writeWordEvent l.actualEntry 226 5 (frame g.machine)] ++
    (Quic.RangeInsert.X86_64.callTrace (Linked.insertEntry l) (insertLinked g l s)).map
      (Insert.traceAccess (Linked.insertEntry l))

theorem performInsert {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (ready : BodyReady g s) (pc : s.rip = addr l.actualEntry 203)
    (space : s.regs.r12 = g.layout.space.base) (packet : s.regs.r13 = machinePacket g) :
    let c := insertLinked g l s
    ∃ es cs t, Fragment l s es cs t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 231 ∧
      t.mem = Quic.RangeInsert.X86_64.callMemory c ∧
      cs = callsAt l (row ⟨62, by decide⟩) (insertArguments g s) c ∧
      c.regs.rdi = g.layout.space.base ∧ c.regs.rsi = addr (frame g.machine) 24 ∧
      c.regs.rdx = addr (frame g.machine) 32 ∧
      Quic.RangeInsert.X86_64.index c = s.regs.rsi ∧
      Quic.RangeInsert.X86_64.packet c = machinePacket g ∧ es.length ≤ 150 ∧ cs.length = 1 ∧ es = insertCallEvents l g s := by
  let a := insertArguments g s
  let c := insertLinked g l s
  obtain ⟨_, args, aReady, aPC, aSpace, aIdx, aPn, idx, pn, argLength, argTrace⟩ := marshalInsert loaded ready pc space packet
  obtain ⟨jump, working, saved, stack, link⟩ :=
    linkedInsertCall loaded aPC aReady.live aReady.working aReady.saved aReady.stack
  obtain ⟨t, helper, tPC, tStack, tLive, status, mem, tWorking, tSaved, _, helperBound⟩ :=
    Insert.run loaded (s := c) rfl aReady.live working saved stack aSpace link
  have idxFrame : c.mem.readSize .q c.regs.rsi = a.mem.readSize .q a.regs.rsi := by
    change (a.mem.writeSize .q (a.regs.rsp - 8) _).readSize .q a.regs.rsi = _
    rw [aIdx, aReady.stack, bodyStackBottom]
    exact wordOutside _ _ _ _ (by
      simpa only [zeroAddress] using frameWordsApart loaded (a := 24) (b := 0) (by decide) (by decide) (by decide))
  have pnFrame : c.mem.readSize .q c.regs.rdx = a.mem.readSize .q a.regs.rdx := by
    change (a.mem.writeSize .q (a.regs.rsp - 8) _).readSize .q a.regs.rdx = _
    rw [aPn, aReady.stack, bodyStackBottom]
    exact wordOutside _ _ _ _ (by
      simpa only [zeroAddress] using frameWordsApart loaded (a := 32) (b := 0) (by decide) (by decide) (by decide))
  have ran := (args.append jump).append helper
  rw [List.nil_append, List.append_nil] at ran
  refine ⟨_, _, t, ran, ⟨tLive, tWorking, tSaved, tStack⟩, tPC, mem, rfl, aSpace, aIdx, aPn,
    idxFrame.trans idx, pnFrame.trans pn, ?_, rfl, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, argLength]
    omega
  · unfold insertCallEvents
    rw [argTrace]
    observe_word
    rw [aPC, aReady.stack, bodyStackBottom]

end Quic.RecvPN.X86_64
