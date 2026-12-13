import Proofs.QuicDerSigGetX86_64Setup

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add callReturn region slice)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem integerPublication {p : Public} {m : Mem} {ret : Address} {start slot : Nat}
    (count : p.bytes.length = p.count) (startPos : 0 < start) (startBound : start ≤ p.count)
    (max : p.count ≤ 72) (published : IntegerOutput (integerPublic p ret start slot) m) :
    let next := (m.readSize .q (address (frameAddress p) 32)).toNat
    next ≤ p.count ∧
    (next = 0 → (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩) ∧
    (0 < next → ∃ scalar,
      (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨next, some scalar⟩ ∧
      slice m.read (address p.signature slot) 32 = scalar) := by
  let suffix := (p.bytes.take p.count).drop start
  have suffixLen : suffix.length = p.count - start := by simp [suffix, count]
  have wordAddress := frameAsStack p 32
  change (match (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
    | none => True
    | some v => m.readSize .q (address (p.sp - 80) 40) = BitVec.ofNat 64 v.next ∧
        match v.magnitude with
        | none => True
        | some bytes => slice m.read (address p.signature slot) 32 = bytes ∧
          Quic.DerIntGet.CanonicalPrefix suffix bytes (v.next - start)) at published
  rw [← wordAddress] at published
  cases decoded : Quic.DerIntGet.parse suffix with
  | none =>
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have zero : (m.readSize .q (address (frameAddress p) 32)).toNat = 0 := by
      rw [published.1]
      decide
    simp [zero, eq]
  | some result =>
    obtain ⟨used, value⟩ := result
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 =
        some ⟨start + used, some value⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have usedBound := (Quic.DerIntGet.parse_canonical decoded).2.1
    rw [suffixLen] at usedBound
    have bound : start + used ≤ p.count := by omega
    have small : start + used < 2^64 := by omega
    have next : (m.readSize .q (address (frameAddress p) 32)).toNat = start + used := by
      rw [published.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    dsimp only
    rw [next]
    refine ⟨bound, ?_, fun _ => ⟨value, eq, published.2.1⟩⟩
    intro impossible
    omega

theorem integerWriteScope {q : Quic.DerIntGet.Public} {a : Address}
    (h : Quic.DerIntGet.Published q a) :
    (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a := by
  unfold Quic.DerIntGet.Published at h
  split at h
  · contradiction
  · exact h.imp id And.right

theorem integerScope {os : OS} {p : Public} {e : Extents} (geometry : Geometry os.profile 210 215 p e)
    {ret : Address} {start slot : Nat} (enough : 64 ≤ p.signatureCapacity) (offset : slot = 0 ∨ slot = 32)
    {a : Address} (h : Quic.DerIntGet.Published (integerPublic p ret start slot) a) :
    LocalWrites p e a := by
  have sigValid := geometry.valid (region p.signature e.signature) (by simp)
  have extent := Nat.le_trans enough geometry.declared.2.2
  rcases integerWriteScope h with next | magnitude
  · exact Or.inl (containedAt (stackWritableValid geometry) (by decide : 40+8 ≤ 80) (by decide) next)
  · apply Or.inr
    have fit : slot+32 ≤ e.signature := by rcases offset with rfl | rfl <;> omega
    exact containedAt sigValid fit (by decide) magnitude

theorem calleeKeepsStackWord {os : OS} {p : Public} {e : Extents}
    (geometry : Geometry os.profile 210 215 p e)
    {ret : Address} {start slot i : Nat} {m t : Mem}
    (enough : 64 ≤ p.signatureCapacity) (offset : slot = 0 ∨ slot = 32)
    (slotValid : i+8 ≤ 72) (apart : i+8 ≤ 32 ∨ 40 ≤ i)
    (frame : ByteFrame (Quic.DerIntGet.Published (integerPublic p ret start slot)) m t) :
    t.readSize .q (address (frameAddress p) i) = m.readSize .q (address (frameAddress p) i) := by
  let f := p.sp - 80
  have stack := stackValid geometry
  have active := Quic.DerIntGet.add_toNat f stack (by decide : 40 < 88)
  apply wordAgreement
  intro j hj
  rw [address_add, frameAsStack]
  have asNat := Quic.DerIntGet.add_toNat f stack (show 8+(i+j) < 88 by omega)
  apply frame
  intro write
  rcases integerWriteScope write with onNext | onScalar
  · change (address f 40).toNat ≤ (address f (8+(i+j))).toNat ∧
      (address f (8+(i+j))).toNat < (address f 40).toNat + 8 at onNext
    omega
  · have inside := (integerScope geometry enough offset write)
    have onStack := Quic.DerIntGet.contains_of_index _ stack (show 8+(i+j) < 88 by omega)
    have scope : (p.stack os.profile).Contains (address f (8+(i+j))) := by
      simpa [Public.stack, stackSizes os] using onStack
    have sigValid := geometry.valid (region p.signature e.signature) (by simp)
    have ext := Nat.le_trans enough geometry.declared.2.2
    have fit : slot+32 ≤ e.signature := by rcases offset with rfl | rfl <;> omega
    exact geometry.writableDisjoint.2.2 _ (containedAt sigValid fit (by decide) onScalar) scope

theorem pushKeepsStackWord (p : Public) (s : Cpu) (link dest : Address)
    (rsp : s.regs.rsp = frameAddress p) {i : Nat} (bound : i+8 ≤ 72) :
    (jumpCall s link dest).mem.readSize .q (address (frameAddress p) i) =
      s.mem.readSize .q (address (frameAddress p) i) := by
  have stack : s.regs.rsp - 8 = p.sp - 80 := by
    rw [rsp]
    change p.sp - 72#64 - 8#64 = p.sp - 80#64
    bv_omega
  change (s.mem.writeSize .q (s.regs.rsp - 8) link).readSize .q (address (frameAddress p) i) = _
  rw [stack, frameAsStack p i]
  simpa only [Quic.DerIntGet.address_zero] using
    (readOtherWord s.mem (p.sp - 80) link (a := 0) (b := 8+i)
      (Or.inl (by omega)) (by decide) (by omega))

structure RegisteredInteger (os : OS) : Prop where
  entry : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile
  first : address (linkedEntry os.profile) 121 ∈ Quic.DerIntGet.linkedCalls os.profile
  second : address (linkedEntry os.profile) 163 ∈ Quic.DerIntGet.linkedCalls os.profile

theorem integerFrame {s t : Cpu} (h : Quic.DerIntGet.X86_64.Frame s t) : Frame s t := by
  refine ⟨?_, h.2⟩
  intro r kept
  apply h.1
  intro clobbered
  apply kept
  simp only [List.mem_cons, List.not_mem_nil, or_false] at clobbered ⊢
  rcases clobbered with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem mappedInteger {os : OS} {l : Load os.profile} {g : Invocation}
    (h : Loaded os l g) (reg : RegisteredInteger os) {s : Cpu} {site start slot : Nat}
    (which : site = 121 ∨ site = 163) (offset : slot = 0 ∨ slot = 32)
    (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity)
    (pc : s.rip = address l.actualEntry site) (live : s.ms = none)
    (rsp : s.regs.rsp = frameAddress (key (os := os) l g.cpu))
    (frame : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem)
    (setup : Prepared (key (os := os) l g.cpu) {s with regs := s.regs.set .rsp (s.regs.rsp - 8)} start slot) :
    let p := key (os := os) l g.cpu
    let q := integerPublic p (address p.entry (site+5)) start slot
    let es := Quic.DerIntGet.X86_64.traceX86 q
    ∃ u t, Executes l.actualEntry (integerActual l)
      [⟨address p.entry site, none, some (p.sp - 80, 8)⟩] s u ∧
      IntegerRun (os := os) l g site es u t ∧ Executes l.actualEntry (integerActual l) es u t ∧
      t.rip = q.continuation ∧ t.ms = none ∧ t.regs.rsp = frameAddress p ∧ Frame s t ∧
      IntegerOutput q t.mem ∧ ByteFrame (Quic.DerIntGet.Published q) u.mem t.mem ∧
      ByteFrame p.stackWritable.Contains s.mem u.mem ∧ ByteFrame (LocalWrites p g.extents) g.cpu.mem u.mem ∧
      ByteFrame (LocalWrites p g.extents) g.cpu.mem t.mem ∧
      (∀ i, i+8 ≤ 72 → i+8 ≤ 32 ∨ 40 ≤ i →
        t.mem.readSize .q (address (frameAddress p) i) = s.mem.readSize .q (address (frameAddress p) i)) := by
  let p := key (os := os) l g.cpu
  have measure : site < imageX86_64.length := by rcases which with rfl | rfl <;> decide
  have registeredSite : site ∈ integerSites os.profile := by
    rcases which with rfl | rfl <;> cases os <;> decide
  obtain ⟨inner, linked⟩ := nestedLoad h.linked registeredSite measure
    (h.geometry.valid (region p.entry imageX86_64.length) (by simp [p]))
  have identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile := by
    refine ⟨linked.1.trans reg.entry, ?_⟩
    rw [linked.2.2.1, h.linked.1]
    exact which.elim (fun a => a.symm ▸ reg.first) (fun a => a.symm ▸ reg.second)
  let entry := jumpCall s (callReturn inner) inner.actualEntry
  have wordSite : s.regs.rsp - 8 = p.sp - 80 := by
    rw [rsp]
    change p.sp - 72#64 - 8#64 = p.sp - 80#64
    bv_omega
  have width : os.profile.callLength = 5 := by cases os <;> rfl
  have ret : callReturn inner = address p.entry (site+5) := by
    rw [callReturn, linked.2.2.2.2, width, address_add]
    rfl
  obtain ⟨t, call, mapped, steps, atRet, remains, stack, abi, _, _, output, writes, through⟩ :=
    runPreparedCall h linked identity which offset enough pc live rsp frame setup
  change Executes l.actualEntry (integerActual l) [⟨s.rip, none, some (s.regs.rsp - 8, 8)⟩] s entry at call
  have callerABI : Frame s entry := by
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r kept
    cases r <;> simp_all [entry, jumpCall, Regs.get, Regs.set]
  have effects := through.trans (writes.mono (fun a changed => integerScope h.geometry enough offset changed))
  have keep i (bound : i+8 ≤ 72) (apart : i+8 ≤ 32 ∨ 40 ≤ i) :
      t.mem.readSize .q (address (frameAddress p) i) = s.mem.readSize .q (address (frameAddress p) i) :=
    (calleeKeepsStackWord h.geometry enough offset bound apart writes).trans
      (pushKeepsStackWord p s _ _ rsp bound)
  have push : ByteFrame p.stackWritable.Contains s.mem entry.mem := by
    apply ByteFrame.word
    intro i hi
    change p.stackWritable.Contains (address (s.regs.rsp - 8) i)
    rw [wordSite]
    exact Quic.DerIntGet.contains_of_index _ (stackWritableValid h.geometry) (show i < 80 by omega)
  rw [pc, wordSite] at call
  have entryRet : jumpCall s (address p.entry (site+5)) inner.actualEntry = entry := by
    rw [← ret]
  rw [ret, entryRet] at mapped steps writes
  rw [ret] at output
  exact ⟨entry, t, call, mapped, steps, atRet.trans ret, remains, stack.trans rsp,
    callerABI.trans (integerFrame abi), output, writes, push, through, effects, keep⟩

end Quic.DerSigGet.X86_64
