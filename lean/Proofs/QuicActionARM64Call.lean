import Proofs.QuicActionARM64Prepare

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def shortTrace (k : Registered.Public) : List InstructionEvent :=
  [ordinary k.entry 23, ordinary k.entry 24]

def tailTrace (k : Registered.Public) : List InstructionEvent :=
  [writeAt k.entry 19 (address k.actions 16), writeAt k.entry 20 k.output,
   ordinary k.entry 21, ordinary k.entry 22]

def traceAt (k : Registered.Public) : List InstructionEvent :=
  beginTrace k ++ (if k.fits then headTrace k ++
    loopTrace k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k) ++ tailTrace k
  else shortTrace k)

theorem returnFrame (s : State) (link : Address) (v : Address) :
    preserved s ((s.writeReg64 (g 0) v).setPC link) := by
  refine ⟨rfl, ?_⟩
  intro r not0 _
  exact readGprOther not0

theorem returnFailure {os : OS} {l : Load os.profile} {input : Input}
    (h : Entry os l input) (short : ¬ (key (os := os) l input).fits) :
    ∃ t, Executes l.actualEntry (continuation l) (traceAt (key (os := os) l input)) input.cpu t ∧
      reg t 0 = 1 ∧ t.mem = input.cpu.mem ∧ (registered os).abi l input t := by
  let s := input.cpu
  let first := place l.actualEntry 23 (prefixState s)
  let second := place l.actualEntry 24 (first.writeReg64 (g 0) 1)
  let result := second.setPC (continuation l)
  have f0 : Ready l.actualEntry first := ⟨h.active, h.image⟩
  have f1 : Ready l.actualEntry second := ⟨h.active, h.image⟩
  have sc := openScope h
  have link : second.readReg64 .lr = continuation l := by
    have lr : reg second 30 = reg s 30 := by
      simp [second, first, read_writeOther (d := 0) (q := 30) (by decide)]
      exact prefixReg s 30 (by decide) (by decide) (by decide) (by decide)
    exact lr.trans h.x30
  have e23 := stepMov (i := ⟨23, by decide⟩) (r := 0) (v := 1) rfl sc f0 rfl
  have e24 := stepRet (i := ⟨24, by decide⟩) rfl sc f1 rfl link
  have start := begin h
  dsimp only at start
  rw [if_neg short] at start
  have run : Executes l.actualEntry (continuation l)
      (beginTrace (key (os := os) l input) ++ shortTrace (key (os := os) l input)) s result :=
    (start.append (e23.append e24)).finish rfl h.active
  refine ⟨result, ?_, ?_, rfl, ⟨rfl, h.active, ?_⟩⟩
  · simpa [traceAt, short] using run
  · exact read_writeSame (by decide : (0 : BitVec 5) ≠ 31)
  · exact frameTrans (prefixFrame s) (returnFrame _ _ _)

theorem CanClear.prepared {os : OS} {l : Load os.profile} {input : Input} {head : State}
    (h : Entry os l input) (fit : (key (os := os) l input).fits)
    (prep : Prepared l input head) :
    let k := key (os := os) l input
    CanClear k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k) head := by
  let k := key (os := os) l input
  have works : k.actionOffset + k.requested ≤ k.extent := fit
  have min : 16 ≤ k.requested := h.geometry.admitted.2.2.1
  have len : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
  refine ⟨?_, ?_, ?_⟩
  · change (Region.mk (address k.actions (k.actionOffset + 16)) (8 * payloadWords k)).Valid
    by_cases zero : payloadWords k = 0
    · have small := (address k.actions (k.actionOffset+16)).isLt
      change (address k.actions (k.actionOffset+16)).toNat + 8 * payloadWords k ≤ 2^64
      omega
    · exact (subRegion h.geometry.listValid (by change k.actionOffset + 16 + 8 * payloadWords k ≤ k.extent; omega)
        (by omega : 0 < 8 * payloadWords k)).1
  · intro j hj
    change j < payloadWords k at hj
    rw [address_assoc, prep.permits]
    exact h.listWritable _ 8 (by change k.actionOffset + 16 + 8*j + 8 ≤ k.extent; omega)
  · intro i hi j hj
    change i < 8 * payloadWords k at hi
    rw [address_assoc]
    apply addressesApart h.geometry.listValid h.geometry.codeValid h.geometry.listCode _ hj
    change k.actionOffset + 16 + i < k.extent
    omega

theorem LoopFrame.preserved {s t : State} (f : LoopFrame s t) : preserved s t := by
  refine ⟨f.context, ?_⟩
  intro i _ outside
  exact f.raw i (by bv_omega) (by bv_omega)

theorem commit {os : OS} {l : Load os.profile} {input : Input} {head post : State}
    (h : Entry os l input) (prep : Prepared l input head) (fit : (key (os := os) l input).fits)
    (clearFrame : LoopFrame head post) (ready : Ready l.actualEntry post)
    (pc : post.pc = site l.actualEntry 19)
    (permits : ∀ a w, post.mem.canWrite a w = head.mem.canWrite a w)
    (bytes : post.mem.read8 = withPayload input.cpu.mem.read8 (key (os := os) l input) (currentKind input)) :
    ∃ t, Walk l.actualEntry (continuation l) (tailTrace (key (os := os) l input)) post t ∧
      reg t 0 = 0 ∧ Completed (key (os := os) l input) (currentKind input) input.cpu.mem.read8 t.mem.read8 ∧
      (registered os).abi l input t ∧ WordStores input.cpu.mem t.mem ∧
      (∀ a, ¬ (key (os:=os) l input).list.Contains a → ¬ (key (os:=os) l input).result.Contains a →
        t.mem.cells a = post.mem.cells a) := by
  let k := key (os := os) l input
  let b := l.actualEntry
  let c := BitVec.ofNat 64 (k.count + k.requested)
  let o := BitVec.ofNat 64 k.actionOffset
  let countAddress := address k.actions 16
  let m1 := post.mem.write64 countAddress c
  let m2 := m1.write64 k.output o
  let s20 := place b 20 (post.setMem m1)
  let s21 := place b 21 (s20.setMem m2)
  let s22 := place b 22 (s21.writeReg64 (g 0) 0)
  let result := s22.setPC (continuation l)
  let sc := openScope h
  have hExtent := h.geometry.admitted.1
  change 24 + k.count ≤ k.extent at hExtent
  have cFit : 16+8 ≤ k.extent := by omega
  have fCount : reg post 0 = k.actions :=
    (clearFrame.registers 0 (by decide) (by decide)).trans prep.actions
  have fValue : post.readReg64 (g 9) = c :=
    (clearFrame.registers 9 (by decide) (by decide)).trans prep.resultCount
  have raw19 := stepStore (i := ⟨19, by decide⟩) (src := g 9) (dst := 0) (off := 16#64)
    rfl sc ready pc (by rw [fCount, permits, prep.permits]; exact h.listWritable 16 8 cFit)
  have e19 : Walk b (continuation l) [writeAt b 19 countAddress] post s20 := by
    rw [fCount, fValue] at raw19
    exact raw19
  have r20 : Ready b s20 := ⟨ready.alive, preserveImage64 ready.image (storeApart h.geometry cFit) c⟩
  have out20 : reg s20 2 = k.output :=
    (clearFrame.registers 2 (by decide) (by decide)).trans prep.output
  have off20 : s20.readReg64 (g 11) = o :=
    (clearFrame.registers 11 (by decide) (by decide)).trans prep.resultOffset
  have raw20 := stepStore (i := ⟨20, by decide⟩) (src := g 11) (dst := 2) (off := 0#64)
    rfl sc r20 rfl (by
      rw [out20, BitVec.add_zero]
      change m1.canWrite k.output 8 = true
      rw [canWrite64, permits, prep.permits]
      exact h.outputWritable)
  have e20 : Walk b (continuation l) [writeAt b 20 k.output] s20 s21 := by
    simpa only [out20, off20, BitVec.add_zero] using raw20
  have r21 : Ready b s21 := ⟨ready.alive, preserveImage64 r20.image (returnApart h.geometry) o⟩
  have r22 : Ready b s22 := ⟨ready.alive, r21.image⟩
  have e21 := stepMov (i := ⟨21, by decide⟩) (r := 0) (v := 0) rfl sc r21 rfl
  have abi : preserved input.cpu post := frameTrans prep.frame clearFrame.preserved
  have lrPost : post.readReg64 .lr = continuation l := by
    have same := abi.2 30 (by decide) (by decide)
    exact same.trans h.x30
  have lr22 : s22.readReg64 .lr = continuation l := by
    change reg (s21.writeReg64 (g 0) 0) 30 = _
    rw [read_writeOther (by decide : (30 : BitVec 5) ≠ 0)]
    exact lrPost
  have e22 := stepRet (i := ⟨22, by decide⟩) rfl sc r22 rfl lr22
  refine ⟨result, e19.append (e20.append (e21.append e22)), ?_, ?_, ⟨rfl, ready.alive, ?_⟩, ?_, ?_⟩
  · exact read_writeSame (by decide : (0 : BitVec 5) ≠ 31)
  · have sValid : (Region.mk countAddress 8).Valid := (subRegion h.geometry.listValid cFit (by decide)).1
    have tValid : (Region.mk k.output 8).Valid := h.geometry.resultValid
    have effect : result.mem.read8 = published input.cpu.mem.read8 k (currentKind input) := by
      change m2.read8 = _
      rw [show m2 = m1.write64 k.output o from rfl, byteWrite64 _ _ _ tValid,
        show m1 = post.mem.write64 countAddress c from rfl, byteWrite64 _ _ _ sValid, bytes]
      rfl
    rw [effect]
    exact publishedMatches h.geometry fit _ _
  · have late : preserved post result := by
      refine ⟨rfl, ?_⟩
      intro i differs _
      change (s21.writeReg64 (g 0) 0).regs.read i = post.regs.read i
      rw [readGprOther differs]
      rfl
    exact frameTrans abi late
  · exact (prep.stores.trans clearFrame.stores).trans
      ((WordStores.write post.mem countAddress c).trans (.write m1 k.output o))
  · intro a away other
    change m2.cells a = post.mem.cells a
    refine (cellsOther m1 k.output o a ?_).trans (cellsOther post.mem countAddress c a ?_)
    · intro i hi eq
      apply other
      rw [eq]
      exact addressIn h.geometry.resultValid hi
    · intro i hi eq
      unfold countAddress at eq
      rw [address_assoc] at eq
      apply away
      rw [eq]
      exact addressIn h.geometry.listValid (i:=16+i) (by change _ < k.extent;omega)

theorem reachedWithCells {os : OS} {l : Load os.profile} {s : Input} (h : Entry os l s) :
    ∃ t, Executes l.actualEntry (continuation l) (traceAt (key (os := os) l s)) s.cpu t ∧
      reg t 0 = status ((key (os := os) l s).commit (currentKind s)) ∧
      Completed (key (os := os) l s) (currentKind s) s.cpu.mem.read8 t.mem.read8 ∧
      (registered os).abi l s t ∧ WordStores s.cpu.mem t.mem ∧
      (∀ a, ¬ (key (os:=os) l s).list.Contains a → ¬ (key (os:=os) l s).result.Contains a →
        t.mem.cells a = s.cpu.mem.cells a) := by
  let k := key (os := os) l s
  by_cases fits : k.fits
  · have first := begin h
    dsimp only at first
    rw [if_pos fits] at first
    obtain ⟨head, header, prep⟩ := prepare h fits
    obtain ⟨post, runLoop, atEnd, ready, frame, permissions, clear, kept⟩ :=
      loop (openScope h) prep.ready (CanClear.prepared h fits prep) prep.pc prep.payloadPtr prep.loopCount
    have finalBytes : post.mem.read8 = withPayload s.cpu.mem.read8 k (currentKind s) := by
      rw [clear, prep.bytes, payloadLength h.geometry]
      rfl
    obtain ⟨t, writes, stat, output, abi, stores, cells⟩ :=
      commit h prep fits frame ready atEnd permissions finalBytes
    have ok : k.commit (currentKind s) = some ⟨k.count + k.requested, k.actionOffset, k.requestValue (currentKind s)⟩ :=
      append_eq_some fits
    have refStatus : status (k.commit (currentKind s)) = 0 := by rw [ok]; rfl
    refine ⟨t, ?_, stat.trans refStatus.symm, output, abi, stores, ?_⟩
    rotate_left
    · intro a away other
      refine (cells a away other).trans ((kept a ?_).trans (prep.cells a away))
      intro i hi eq
      rw [address_assoc] at eq
      apply away
      rw [eq]
      have side : k.actionOffset + k.requested ≤ k.extent := fits
      have len : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
      change i < 8 * payloadWords k at hi
      exact addressIn h.geometry.listValid (i:=k.actionOffset+16+i) (by change _ < k.extent;omega)
    have walk := first.append (header.append (runLoop.append writes))
    have traceEq : traceAt k = beginTrace k ++
        (headTrace k ++ (loopTrace k.entry (address k.actions (k.actionOffset+16)) (payloadWords k) ++ tailTrace k)) := by
      simp [traceAt, fits, List.append_assoc]
    rw [traceEq]
    exact walk.finish abi.1 abi.2.1
  · obtain ⟨t, run, stat, mem, abi⟩ := returnFailure h fits
    have nope : k.commit (currentKind s) = none := append_eq_none (Nat.lt_of_not_ge fits)
    have refStatus : status (k.commit (currentKind s)) = 1 := by rw [nope]; rfl
    refine ⟨t, run, stat.trans refStatus.symm, ?_, abi, by rw [mem];exact .refl _, by rw [mem];intros;rfl⟩
    rw [mem]
    exact unchangedCompleted fits _

theorem reachedWithStores {os : OS} {l : Load os.profile} {s : Input} (h : Entry os l s) :
    ∃ t, Executes l.actualEntry (continuation l) (traceAt (key (os := os) l s)) s.cpu t ∧
      reg t 0 = status ((key (os := os) l s).commit (currentKind s)) ∧
      Completed (key (os := os) l s) (currentKind s) s.cpu.mem.read8 t.mem.read8 ∧
      (registered os).abi l s t ∧ WordStores s.cpu.mem t.mem := by
  obtain ⟨t,run,stat,out,abi,stores,_⟩ := reachedWithCells h
  exact ⟨t,run,stat,out,abi,stores⟩

theorem reached {os : OS} {l : Load os.profile} {s : Input} (h : Entry os l s) :
    ∃ t, Executes l.actualEntry (continuation l) (traceAt (key (os := os) l s)) s.cpu t ∧
      reg t 0 = status ((key (os := os) l s).commit (currentKind s)) ∧
      Completed (key (os := os) l s) (currentKind s) s.cpu.mem.read8 t.mem.read8 ∧
      (registered os).abi l s t := by
  obtain ⟨t,run,stat,out,abi,_⟩ := reachedWithStores h
  exact ⟨t,run,stat,out,abi⟩

end Quic.Action.ARM64
