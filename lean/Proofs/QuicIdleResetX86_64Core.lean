import Expected.QuicIdleResetX86_64Core
import Proofs.QuicIdleResetArithmetic
import Proofs.QuicIdleResetX86_64Leaf
import Proofs.QuicIdleResetX86_64Active
import Proofs.QuicIdleResetX86_64Return

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

set_option maxRecDepth 5000
set_option maxHeartbeats 160000

private def optionalOutput (s : Cpu) : List (Word × Word) :=
  ((ptoResult s).toList.map fun p => (frameBase s+48,p))

private def laterWords (base : Word) (s : Cpu) : List (Word × Word) :=
  if waitWord s = 0 then [] else callWords base s (waitWord s) ++ optionalOutput s

private theorem optionalFold (m : Mem) (stack : Word) (output : Option Word) :
    (match output with
      | some p => m.writeSize .q (stack+48) p
      | none => m) =
    (output.toList.map fun p => (stack+48,p)).foldl (fun mem (a,v) => mem.writeSize .q a v) m := by
  cases output <;> rfl

private theorem postMemoryFold (base : Word) (s : Cpu) :
    postMemory base s = (laterWords base s).foldl (fun m (a,v) => m.writeSize .q a v) (spilled s) := by
  by_cases h : waitWord s = 0
  · simp only [postMemory, laterWords, if_pos h, List.foldl_nil]
  · simp only [postMemory, laterWords, if_neg h, List.foldl_append, optionalOutput]
    exact optionalFold (callMemory base s (waitWord s)) (frameBase s) (ptoResult s)

private theorem laterApart (base : Word) (s : Cpu) (a : Word) (n : Nat)
    (h : apart a n (frameBase s) 72) :
    ∀ item ∈ laterWords base s, apart a n item.1 8 := by
  intro v hv
  unfold laterWords at hv
  split at hv
  · exact (List.not_mem_nil hv).elim
  · rcases List.mem_append.mp hv with hc | ho
    · exact callApart base s (waitWord s) h v hc
    · obtain ⟨val,_,rfl⟩ := List.mem_map.mp ho
      simpa only [BitVec.add_zero] using subApart h (i := 0) (j := 48) (m := n) (n := 8) (by omega) (by decide)

private theorem stableInput (base : Word) (s : Cpu) (a : Word) (h : apart a 8 (frameBase s) 72) :
    (postMemory base s).readSize .q a = s.mem.readSize .q a := by
  rw [postMemoryFold]
  apply read_word_unchanged
  intro i hi
  exact (foldRead (laterWords base s) a 8 (spilled s) (laterApart base s a 8 h) i hi).trans
    (foldRead (savedWords s) a 8 s.mem (savedApart s h) i hi)

private theorem postCode (base : Word) (s : Cpu) (r w x : Word → Prop) (e : Entry base s r w x) :
    memoryImage base (postMemory base s) = byteImage := by
  rw [postMemoryFold]
  exact imageStable base (spilled s) (laterWords base s)
    (imageStable base s.mem (savedWords s) e.image (savedApart s e.codeStack))
    (laterApart base s base byteImage.length e.codeStack)

private theorem preservedSlot (base : Word) (s : Cpu) (n : Nat)
    (eligible : n+8 ≤ 32 ∧ 8 ≤ n ∨ n = 64) :
    (postMemory base s).readSize .q (frameBase s + BitVec.ofNat 64 n) =
      (spilled s).readSize .q (frameBase s + BitVec.ofNat 64 n) := by
  let f := frameBase s
  have apartLocal (off : Nat) (low : 32 ≤ off) (hi : off+8 ≤ 56) :
      apart (f+BitVec.ofNat 64 n) 8 (f+BitVec.ofNat 64 off) 8 := by
    rcases eligible with h|rfl
    · exact separateOffset f (by omega) (by omega)
    · exact apartSymm (separateOffset f (by omega) (by decide))
  have apartReturn : apart (f+BitVec.ofNat 64 n) 8 f 8 := by
    have h : 8 ≤ n := by rcases eligible with h|h <;> omega
    have h' : n+8 ≤ 2^64 := by rcases eligible with h|h <;> omega
    simpa only [BitVec.add_zero] using apartSymm
      (separateOffset f (i := 0) (j := n) (m := 8) (n := 8) (by omega) h')
  rw [postMemoryFold]
  apply read_word_unchanged
  intro i hi
  refine foldRead (laterWords base s) _ 8 (spilled s) ?_ i hi
  intro a ha
  unfold laterWords at ha
  split at ha
  · exact (List.not_mem_nil ha).elim
  · rcases List.mem_append.mp ha with hc | ho
    · simp only [callWords, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl
      · exact apartLocal 32 (by decide) (by decide)
      · exact apartLocal 40 (by decide) (by decide)
      · exact apartReturn
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ho
      exact apartLocal 48 (by decide) (by decide)

private theorem returnSlots (base : Word) (s : Cpu) :
    (postMemory base s).readSize .q (frameBase s+8) = s.regs.rdi ∧
    (postMemory base s).readSize .q (frameBase s+16) = s.regs.rsi ∧
    (postMemory base s).readSize .q (frameBase s+24) = s.regs.rdx ∧
    (postMemory base s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  let f := frameBase s
  let a := s.mem.writeSize .q (f+8) s.regs.rdi
  let b := a.writeSize .q (f+16) s.regs.rsi
  let c := b.writeSize .q (f+24) s.regs.rdx
  have sep8_16 : apart (f+8) 8 (f+16) 8 := separateOffset f (i := 8) (j := 16) (by decide) (by decide)
  have sep8_24 : apart (f+8) 8 (f+24) 8 := separateOffset f (i := 8) (j := 24) (by decide) (by decide)
  have sep16_24 : apart (f+16) 8 (f+24) 8 := separateOffset f (i := 16) (j := 24) (by decide) (by decide)
  have a8 : c.readSize .q (f+8) = s.regs.rdi :=
    (stableWord b _ _ _ sep8_24).trans ((stableWord a _ _ _ sep8_16).trans (read_write_word s.mem _ _))
  have a16 : c.readSize .q (f+16) = s.regs.rsi :=
    (stableWord b _ _ _ sep16_24).trans (read_write_word a _ _)
  have a24 : c.readSize .q (f+24) = s.regs.rdx := read_write_word b _ _
  have caller : f+64 = s.regs.rsp := by unfold f frameBase; bv_omega
  have sep (off : Nat) (h : off+8 ≤ 64) : apart (f+64) 8 (f+BitVec.ofNat 64 off) 8 :=
    apartSymm (separateOffset f (i := off) (j := 64) h (by decide))
  have original : c.readSize .q (f+64) = s.mem.readSize .q (f+64) :=
    (stableWord b _ _ _ (sep 24 (by decide))).trans
      ((stableWord a _ _ _ (sep 16 (by decide))).trans (stableWord s.mem _ _ _ (sep 8 (by decide))))
  refine ⟨(preservedSlot base s 8 (by decide)).trans a8, (preservedSlot base s 16 (by decide)).trans a16,
    (preservedSlot base s 24 (by decide)).trans a24, ?_⟩
  rw [← caller]
  exact (preservedSlot base s 64 (by decide)).trans original

private theorem finish (s u : Cpu) (r w x : Word → Prop) (e : Entry s.rip s r w x)
    (ip : u.rip = address s.rip 183)
    (live : u.ms = none) (sp : u.regs.rsp = frameBase s+8)
    (mem : u.mem = postMemory s.rip s) (nv : nonvolatile u = nonvolatile s)
    (am : ambient u = ambient s) (val : u.regs.rax = idleDeadline (inputs s)) :
    ∃ t, Fetched s.rip u (localTail s.rip s) t ∧ t.mem = finalMemory s ∧ Abi s t := by
  obtain ⟨saveConn,saveClock,saveKeep,saveReturn⟩ := returnSlots s.rip s
  obtain ⟨t, run, final, ret, stack, status, done, hn, ha⟩ :=
    return_equal s.rip u s r w x e ip live sp
      ((congrArg (memoryImage s.rip) mem).trans (postCode s.rip s r w x e))
      ((congrArg (fun m : Mem => m.readSize .q (frameBase s+8)) mem).trans saveConn)
      ((congrArg (fun m : Mem => m.readSize .q (frameBase s+16)) mem).trans saveClock)
      ((congrArg (fun m : Mem => m.readSize .q (frameBase s+24)) mem).trans saveKeep)
      ((congrArg (fun m : Mem => m.readSize .q s.regs.rsi) mem).trans (stableInput s.rip s _ e.clockStack))
      ((congrArg (fun m : Mem => m.readSize .q s.regs.rdx) mem).trans (stableInput s.rip s _ e.keepStack))
      ((congrArg (fun m : Mem => m.readSize .q s.regs.rsp) mem).trans saveReturn)
  refine ⟨t, run, ?_, ret, stack, status, done, hn.trans nv, ha.trans am⟩
  rw [final, mem, val, (arithmetic_equal (inputs s)).2]
  rfl

private theorem ptoStatus (s : Cpu) :
    (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).1 = 0 ↔ (ptoResult s).isSome := by
  unfold ptoResult Quic.PTOPeriodUncapped.result Quic.PTOPeriodUncapped.period
  dsimp only
  by_cases h : (ptoInputs (inputs s)).space.toNat ≤ 2 ∧
      Quic.PTOPeriodUncapped.duration (ptoInputs (inputs s)).space
        (ptoInputs (inputs s)).smooth (ptoInputs (inputs s)).variance
        (ptoInputs (inputs s)).delay (ptoInputs (inputs s)).count < 2^64
  · rw [if_pos h]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rw [if_neg h]
    decide

private theorem resumedWait (s u : Cpu)
    (h : waitWord s ≠ 0) (mem : u.mem = postMemory s.rip s) :
    u.mem.readSize .q (frameBase s+32) = waitWord s := by
  rw [mem, postMemory, if_neg h]
  let f := frameBase s
  let init := (spilled s).writeSize .q (f+32) (waitWord s)
  let next := init.writeSize .q (f+40) 2
  have a : apart (f+32) 8 (f+40) 8 := separateOffset f (i := 32) (j := 40) (by decide) (by decide)
  have b : apart (f+32) 8 f 8 := apartSymm (by
    simpa only [BitVec.add_zero] using separateOffset f (i := 0) (j := 32)
      (m := 8) (n := 8) (by decide) (by decide))
  have c : apart (f+32) 8 (f+48) 8 := separateOffset f (i := 32) (j := 48) (by decide) (by decide)
  have keep : (callMemory s.rip s (waitWord s)).readSize .q (f+32) = waitWord s := by
    simp only [callMemory, callWords, List.foldl_cons, List.foldl_nil]
    exact (stableWord next _ _ _ b).trans ((stableWord init _ _ _ a).trans (read_write_word (spilled s) _ _))
  cases hp : ptoResult s with
  | none => exact keep
  | some p => exact (stableWord (callMemory s.rip s (waitWord s)) _ _ _ c).trans keep

theorem core_equal : CoreExpected := by
  intro s r w x e
  let base := s.rip
  let f := frameBase s
  obtain ⟨u, save, iu, lu, mu, spu, loc, peer, connU, clockU, keepU, nu, au⟩ := save_equal base s r w x e
  have spilledCode : memoryImage base u.mem = byteImage := (congrArg (memoryImage base) mu).trans
    (imageStable base s.mem (savedWords s) e.image (savedApart s e.codeStack))
  obtain ⟨v, select, iv, lv, mv, minimum, spv, connV, clockV, keepV, nv, av⟩ :=
    select_equal base u iu lu spilledCode e.codeCanonical
  rw [loc, peer] at select minimum
  have selected : v.regs.rax = waitWord s := minimum
  obtain ⟨q, call, lq, nq, aq, connQ, callShape⟩ :=
    call_equal base s v r w x (waitWord s) e iv lv (mv.trans mu) (spv.trans spu) (connV.trans connU) selected
  have head := append save (append select call)
  have hhead : Fetched base s (localTrace base s) q := by
    simpa only [localTrace, List.append_assoc] using head
  have keptN := nq.trans (nv.trans nu)
  have keptA := aq.trans (av.trans au)
  by_cases h : waitWord s = 0
  · rw [if_pos h] at callShape
    obtain ⟨qp, qm, qs⟩ := callShape
    have qm' : q.mem = postMemory base s := by rw [postMemory, if_pos h]; exact qm
    have imageQ : memoryImage base q.mem = byteImage := (congrArg (memoryImage base) qm').trans (postCode base s r w x e)
    obtain ⟨a, disabledRun, ap, aa, af⟩ := disabled_equal .idle base q qp lq imageQ
    have amem : a.mem = postMemory base s := (congrArg Prod.fst af).trans qm'
    have alive : a.ms = none := (congrArg (Prod.fst ∘ Prod.snd) af).trans lq
    have stack : a.regs.rsp = f+8 := (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) af).trans qs
    have norm := timerFrame_mathFrame af
    have nonvol : nonvolatile a = nonvolatile s :=
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) norm).trans keptN
    have ambientEq : ambient a = ambient s :=
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) norm).trans keptA
    have value : a.regs.rax = idleDeadline (inputs s) := by
      rw [aa, ← (arithmetic_equal (inputs s)).1]
      change disabled = checkedIdle (inputs s).clockUs (waitWord s) (ptoResult s)
      rw [checkedIdle, if_pos h]
    obtain ⟨t, tail, memory, abi⟩ := finish s a r w x e ap alive stack amem nonvol ambientEq value
    let trace := disabledTrace base s
    have run : Fetched base s trace t := by
      have whole := append hhead (append disabledRun tail)
      simpa only [trace, disabledTrace, List.append_assoc] using whole
    exact ⟨trace, t, by unfold schedule; rw [if_pos h], by unfold fetchedInvocation; rw [if_pos h]; exact ⟨run,rfl⟩, memory, abi⟩
  · rw [if_neg h] at callShape
    obtain ⟨qp, qm, qs, qspace, qout⟩ := callShape
    have qdf : q.flags.df = false := by
      have same : q.flags.df = s.flags.df :=
        congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) keptA
      exact same.trans e.directionClear
    obtain ⟨leaf, io, leafInputs, leafReturn⟩ :=
      leafReady base s q (waitWord s) r w x e lq qp qdf qm connQ qs qspace qout
    obtain ⟨b, nested, bm, bn, _⟩ := Quic.PTOPeriodUncapped.X86_64.equal (ptoBase base) q r w x leaf io
    have av : LeafArgs s q := ⟨leafInputs, connQ, qspace, qout, qs⟩
    obtain ⟨bres, bsp, br, bl, bnv, bam⟩ := bn
    have post : b.mem = postMemory base s := by
      rw [bm, Quic.PTOPeriodUncapped.X86_64.referenceMemory, leafInputs, qout, qm, postMemory, if_neg h]
      rfl
    have resume : b.rip = continuation base := br.trans leafReturn
    have clockSpill := (returnSlots base s).2.1
    have clockSaved : b.mem.readSize .q (b.regs.rsp+8) = s.regs.rsi := by
      rw [post, bsp, qs, BitVec.add_assoc]
      exact clockSpill
    have waitSaved : b.mem.readSize .q (b.regs.rsp+24) = waitWord s := by
      rw [bsp, qs, BitVec.add_assoc]
      exact resumedWait s b h post
    have foundPeriod (p : Word) (hp : p ∈ ptoResult s) : b.mem.readSize .q (b.regs.rsp+40) = p := by
      have value : ptoResult s = some p := Option.mem_def.mp hp
      rw [post, postMemory, if_neg h, value, bsp, qs, BitVec.add_assoc]
      exact read_write_word (callMemory base s (waitWord s)) _ _
    have status : b.regs.rax = 0 ↔ (ptoResult s).isSome := by
      rw [bres, leafInputs]
      exact ptoStatus s
    obtain ⟨a, active, ap, va, frame⟩ := active_equal base b s.regs.rsi (waitWord s) (ptoResult s)
      resume bl ((congrArg (memoryImage base) post).trans (postCode base s r w x e)) e.codeCanonical
      clockSaved waitSaved h status foundPeriod
    have sClock : b.mem.readSize .q s.regs.rsi = (inputs s).clockUs := by
      rw [post]
      exact stableInput base s _ e.clockStack
    rw [sClock, bsp, qs] at active
    have amem : a.mem = postMemory base s := (congrArg Prod.fst frame).trans post
    have alive : a.ms = none := (congrArg (Prod.fst ∘ Prod.snd) frame).trans bl
    have stack : a.regs.rsp = f+8 := (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) frame).trans (bsp.trans (congrArg (·+8) qs))
    have nonvol : nonvolatile a = nonvolatile s :=
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) frame).trans (bnv.trans keptN)
    have ambientEq : ambient a = ambient s :=
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) frame).trans (bam.trans keptA)
    have value : a.regs.rax = idleDeadline (inputs s) := by
      rw [va, sClock]
      exact (arithmetic_equal (inputs s)).1
    obtain ⟨t, tail, memory, abi⟩ := finish s a r w x e ap alive stack amem nonvol ambientEq value
    let trace := checkedTrace base s q
    have run : Fetched base b (activeTail base s) t := append active tail
    refine ⟨trace, t, ?_, ?_, memory, abi⟩
    · unfold schedule
      rw [if_neg h]
      exact ⟨q, av, rfl⟩
    · unfold fetchedInvocation
      rw [if_neg h]
      exact ⟨q, b, av, hhead, qp, leafReturn, nested, resume, run, rfl⟩

end Quic.IdleReset.X86_64
