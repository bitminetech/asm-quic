import Proofs.QuicDerSigPutX86_64Middle

set_option maxHeartbeats 1500000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (address address_add address_nat contains_address region slice callReturn)
open Quic.DerIntPut.X86_64 (ByteFrame agreeReadN)
open Quic.Put24.Contract (Load)

theorem prologueFrame {os : OS} {l : Load os.profile} {g : Guest} (entry : Loaded os l g) :
    ByteFrame (frameOf os (key (os := os) l g)) g.cpu.mem (prologueState l.actualEntry g.cpu).mem := by
  intro a outside
  apply (prologueSegment entry).frameMemory a
  intro inside
  exact outside (.inr (by cases os <;> exact inside))

theorem stackWordOther {frame : Address} (valid : (region frame 56).Valid)
    (m : Mem) (v : Address) (write read : Nat) (wb : write+8 ≤ 56) (rb : read+8 ≤ 56)
    (apart : write+8 ≤ read ∨ read+8 ≤ write) :
    (m.writeSize .q (address frame write) v).readSize .q (address frame read) =
      m.readSize .q (address frame read) := by
  apply readWordOther
  intro i hi j hj eq
  rw [address_add, address_add] at eq
  have a := address_nat valid (show write+i < 56 by omega)
  have b := address_nat valid (show read+j < 56 by omega)
  rw [eq, b] at a
  omega

theorem wordFrame {m t : Mem} {allowed : Address → Prop}
    (f : ByteFrame allowed m t) (a : Address) (outside : ∀ i < 8, ¬ allowed (address a i)) :
    t.readSize .q a = m.readSize .q a :=
  agreeReadN m t a 8 (fun i hi => f _ (outside i hi))

theorem calleeKeptWord {os : OS} {l c : Load os.profile} {g : Guest} {u : Cpu} {t : Guest} {second : Bool}
    (entry : Loaded os l g) (call : Called os l c g u t second)
    (i : Nat) (bound : i+8 ≤ 56)
    (exclude : if second then i+8 ≤ 40 ∨ 48 ≤ i else i+8 ≤ 32 ∨ 40 ≤ i) :
    let frame := (key (os := os) l g).stackBase os.profile
    t.cpu.mem.readSize .q (address frame i) = u.mem.readSize .q (address frame i) := by
  dsimp only
  let p := key (os := os) l g
  let frame := p.stackBase os.profile
  let ret := if second then 65 else 32
  let q := integerKey os.profile p second ret
  have valid : (region frame 56).Valid := by cases os <;> exact entry.geometry.stackValid
  have cap : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  obtain ⟨_, dstInside⟩ := integerDestinationFits entry.geometry cap second ret
  have countEq : q.written = address frame (if second then 40 else 32) := by cases os <;> cases second <;> rfl
  apply wordFrame (calleeFrame entry call)
  intro j hj h
  rw [address_add] at h
  have ij : i+j < 56 := by omega
  rcases h with h | h
  · have stack : (p.stack os.profile).Contains (address frame (i+j)) := by
      cases os <;> exact contains_address valid ij
    exact entry.geometry.outputDisjoint.2.1 _ (dstInside _ h) stack
  · change (region q.written 8).Contains (address frame (i+j)) at h
    rw [countEq] at h
    have nat := address_nat valid ij
    cases second
    · change i+8 ≤ 32 ∨ 40 ≤ i at exclude
      change (address frame 32).toNat ≤ (address frame (i+j)).toNat ∧
        (address frame (i+j)).toNat < (address frame 32).toNat + 8 at h
      rw [address_nat valid (show 32 < 56 by decide), nat] at h
      omega
    · change i+8 ≤ 40 ∨ 48 ≤ i at exclude
      change (address frame 40).toNat ≤ (address frame (i+j)).toNat ∧
        (address frame (i+j)).toNat < (address frame 40).toNat + 8 at h
      rw [address_nat valid (show 40 < 56 by decide), nat] at h
      omega

theorem firstCount {os : OS} {l a : Load os.profile} {g : Guest} {u : Cpu} {t : Guest}
    (e : Loaded os l g) (first : Called os l a g u t false)
    (fr : ByteFrame (frameOf os (key (os := os) l g)) g.cpu.mem u.mem) :
    let p := key (os := os) l g
    t.cpu.mem.readSize .q (address (p.stackBase os.profile) 32) = BitVec.ofNat 64 p.r.bytes := by
  dsimp only
  let p := key (os := os) l g
  let s := g.cpu
  let q := integerKey os.profile p false 32
  have run := first.run
  rw [← first.sameKey] at run
  have result := (Quic.DerIntPut.X86_64.output os a (integerGuest g u) t _ first.loaded run).2.1
  change t.cpu.mem.readSize .q (Quic.DerIntPut.X86_64.key (os := os) a u).written =
    BitVec.ofNat 64 (Quic.DerIntPut.reference
      (slice u.mem.read (Quic.DerIntPut.X86_64.key (os := os) a u).src 32)).length at result
  have source : slice u.mem.read p.src 32 = slice s.mem.read p.src 32 := by
    apply Quic.DerIntPut.slice_ext
    intro i hi
    apply fr
    have inSrc : p.source.Contains (address p.src i) := contains_address e.geometry.valuesValid.1 (by omega)
    intro owns
    exact owns.elim (fun h => (geometryValueSources e.geometry).1 _ h inSrc)
      (fun h => (geometryValueSources e.geometry).2.2 _ (stackWritableInside h) inSrc)
  rw [first.sameKey] at result
  change t.cpu.mem.readSize .q q.written = BitVec.ofNat 64 (Quic.DerIntPut.reference (slice u.mem.read q.src 32)).length at result
  rw [show q.src = p.src from Quic.DerIntPut.address_zero p.src, source,
    (scalar_size (Quic.DerIntPut.length_slice s.mem.read p.src 32)).1] at result
  cases os <;> exact result

theorem firstWords {os : OS} {l a : Load os.profile} {g : Guest} {t : Guest}
    (e : Loaded os l g) (first : Called os l a g (prologueState l.actualEntry g.cpu) t false) :
    let p := key (os := os) l g
    let frame := p.stackBase os.profile
    t.cpu.mem.readSize .q (address frame 8) = p.src ∧
    t.cpu.mem.readSize .q (address frame 16) = p.dst ∧
    t.cpu.mem.readSize .q (address frame 24) = p.written ∧
    t.cpu.mem.readSize .q (address frame 32) = BitVec.ofNat 64 p.r.bytes := by
  dsimp only
  let p := key (os := os) l g
  let frame := p.stackBase os.profile
  let s := g.cpu
  let u := prologueState l.actualEntry s
  let m1 := s.mem.writeSize .q (address frame 8) p.src
  let m2 := m1.writeSize .q (address frame 16) p.dst
  let m3 := m2.writeSize .q (address frame 24) p.written
  have valid : (region frame 56).Valid := by cases os <;> exact e.geometry.stackValid
  have prologue := prologueSegment e
  have memory : u.mem = m3.writeSize .q frame (address l.actualEntry 32) := prologue.memory
  have keepRet (n : Nat) (lo : 8 ≤ n) (hi : n+8 ≤ 56) :
      u.mem.readSize .q (address frame n) = m3.readSize .q (address frame n) := by
    rw [memory]
    have w := stackWordOther valid m3 (address l.actualEntry 32) 0 n (by decide) hi (.inl lo)
    rw [Quic.DerIntPut.address_zero] at w
    exact w
  have atR := calleeKeptWord e first 8 (by decide) (by decide)
  have atD := calleeKeptWord e first 16 (by decide) (by decide)
  have atW := calleeKeptWord e first 24 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine atR.trans ((keepRet 8 (by decide) (by decide)).trans ?_)
    unfold m3
    rw [stackWordOther valid m2 p.written 24 8 (by decide) (by decide) (.inr (by decide))]
    unfold m2
    rw [stackWordOther valid m1 p.dst 16 8 (by decide) (by decide) (.inr (by decide))]
    exact readWordWrite s.mem _ _
  · refine atD.trans ((keepRet 16 (by decide) (by decide)).trans ?_)
    unfold m3
    rw [stackWordOther valid m2 p.written 24 16 (by decide) (by decide) (.inr (by decide))]
    exact readWordWrite m1 _ _
  · exact atW.trans ((keepRet 24 (by decide) (by decide)).trans (readWordWrite m2 _ _))
  · exact firstCount e first (prologueFrame e)

theorem secondCall {os : OS} {l a b : Load os.profile} {g : Guest} {t : Guest}
    (entry : Loaded os l g) (links : Linked l a b)
    (first : Called os l a g (prologueState l.actualEntry g.cpu) t false) :
    let p := key (os := os) l g
    let v := middleState l.actualEntry t.cpu
    Middle l.actualEntry (nestedEntry l) (p.stackBase os.profile) t.cpu v ∧
      ∃ z, Called os l b g v z true := by
  dsimp only
  let p := key (os := os) l g
  let frame := p.stackBase os.profile
  let v := middleState l.actualEntry t.cpu
  let q := integerKey os.profile p true 65
  have old : ByteFrame (frameOf os p) g.cpu.mem t.cpu.mem :=
    (prologueFrame entry).trans (widenedFrame entry first)
  have codeLen : Quic.DerIntPut.imageExtent os.profile = 95 := by cases os <;> rfl
  have codeValid : (region (nestedEntry l) 95).Valid := by cases os <;> exact entry.geometry.codeValid.2.1
  have writableOutside {a : Address} {r} (h : r ∈ [p.source, region p.entry imageX86_64.length,
      region p.integerEntry (Quic.DerIntPut.imageExtent os.profile),
      region p.returnPC (Quic.DerIntPut.returnWidth os.profile)]) (inside : r.Contains a) :
      ¬ frameOf os p a := by
    intro owns
    exact owns.elim
      (fun hd => entry.geometry.privateWritable p.destination List.mem_cons_self r h a hd inside)
      (fun hs => entry.geometry.privateWritable (p.stack os.profile)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) r h a
        (stackWritableInside hs) inside)
  have image : HasImage l.actualEntry t.cpu.mem :=
    wrapperImageFrame entry.image old (fun _ hi =>
      writableOutside (List.mem_cons_of_mem _ List.mem_cons_self) (contains_address entry.geometry.codeValid.1 hi))
  have link : l.actualEntry - 96 = nestedEntry l := by cases os <;> rfl
  have canon : canonical (l.actualEntry-96) = true := by
    rw [link]
    have localAt := contains_address codeValid (show 0 < 95 by decide)
    rw [Quic.DerIntPut.address_zero] at localAt
    exact (entry.executable _ (.inr (by exact localAt))).2
  have pc : t.cpu.rip = address l.actualEntry 32 := by
    have ret : callReturn a = address l.actualEntry 32 := by
      rw [callReturn, links.firstCall]
      change address (address l.actualEntry (nestedSite os.profile false)) os.profile.callLength = _
      rw [address_add, callOffset]
      rfl
    exact first.run.2.1.trans ret
  have sp : t.cpu.regs.rsp = frame + 8 :=
    first.sp.trans (congrArg (fun n : Address => n+8) (prologueSegment entry).sp)
  have mid := middleSegment link pc sp first.live image canon
  refine ⟨mid, ?_⟩
  have valid : (region frame 48).Valid := by
    have big : (region frame 56).Valid := by cases os <;> exact entry.geometry.stackValid
    change frame.toNat + 56 ≤ 2^64 at big
    change frame.toNat + 48 ≤ 2^64
    omega
  have midFrame : ByteFrame (frameOf os p) t.cpu.mem v.mem := by
    rw [mid.mem]
    apply ByteFrame.word
    intro i hi
    exact .inr (by cases os <;> exact contains_address valid (show i < 48 by omega))
  have mem := old.trans midFrame
  have integerImage : Quic.DerIntPut.X86_64.HasImage (nestedEntry l) v.mem := by
    apply integerImageFrame entry.integerImage mem
    intro i hi
    have atCode := contains_address codeValid hi
    apply writableOutside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [codeLen]
  obtain ⟨wR, wD, _, wN⟩ := firstWords entry first
  have args : v.regs.rdi = q.src ∧ v.regs.rsi = q.dst ∧ v.regs.rdx = q.written ∧
      v.regs.rsp = q.stack ∧ v.mem.readSize .q v.regs.rsp = q.returnPC := by
    refine ⟨?_, ?_, ?_, mid.sp, ?_⟩
    · rw [mid.src, wR]
      rfl
    · rw [mid.dst, wD, wN]
      change p.dst + BitVec.ofNat 64 p.r.bytes + 2 = address p.dst (2+p.r.bytes)
      unfold address
      rw [BitVec.ofNat_add]
      bv_omega
    · cases os <;> exact mid.written
    · rw [mid.sp, mid.mem]
      exact readWordWrite _ _ _
  have sameSource (a : Address) (inside : p.source.Contains a) : v.mem.read a = g.cpu.mem.read a :=
    mem a (writableOutside List.mem_cons_self inside)
  obtain ⟨loaded, same⟩ := nestedLoad entry links true (links.secondEntry.trans mid.pc.symm)
    mid.live integerImage sameSource args
  exact invoke entry true links.secondEntry loaded same

end Quic.DerSigPut.X86_64
