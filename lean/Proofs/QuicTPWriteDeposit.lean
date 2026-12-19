import Proofs.QuicTPWriteReload

namespace Quic.TPWrite.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)

def SpillSlot (p : Profile) (b : Buffers) (a : Address) :=
  inside (b.locals p) a 8 ∧ (a.toNat + 8 ≤ (b.work p).toNat ∨ (b.work p).toNat + 64 ≤ a.toNat)

def Keeps (p : Profile) (b : Buffers) (m t : Bytes) :=
  ∀ x, SpillSlot p b x → wordAt t x = wordAt m x

def deposit (p : Profile) (b : Buffers) (m : Bytes) (key v : Varint) (dst : Address) :=
  written (written (written m (field p b 24) dst) (field p b 0) (BitVec.ofNat 64 key.val))
    (field p b 8) (BitVec.ofNat 64 v.val)

structure Deposited (p : Profile) (b : Buffers) (m t : Bytes) (key v : Varint) (dst : Address) : Prop where
  idWord : wordAt t (field p b 0) = BitVec.ofNat 64 key.val
  valueWord : wordAt t (field p b 8) = BitVec.ofNat 64 v.val
  available : wordAt t (field p b 16) = 17
  dest : wordAt t (field p b 24) = dst
  stable : Stable p b t m
  packet : SamePacket b m t
  keeps : Keeps p b m t

variable {p : Profile} {b : Buffers} {m t u : Bytes} {key v : Varint} {dst : Address}

theorem SamePacket.trans (a : SamePacket b m t) (d : SamePacket b t u) :
    SamePacket b m u := fun i hi => (d i hi).trans (a i hi)

theorem Keeps.trans (a : Keeps p b m t) (d : Keeps p b t u) :
    Keeps p b m u := fun x hx => (d x hx).trans (a x hx)

theorem Stable.write {x : Address} (hx : inside (b.scratch p) x 8) (m : Bytes) (w : Address) :
    Stable p b (written m x w) m := by
  intro a ha
  have outside : ¬ (x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + 8) :=
    fun hit => ha.2.2 (Quic.StreamFree.Registered.submem hx hit)
  simp only [written,Write.apply,if_neg outside]

theorem Served.stable (h : Served p b m t key v) (g : Geometry p b) : Stable p b t m :=
  fun a ha => h.kept a (fun hit => ha.2.2 (g.loanFit hit))

structure Cell (p : Profile) (b : Buffers) (v : Address) : Prop where
  read : inside (b.stack p) v 8
  write : inside (b.scratch p) v 8
  fit : v.toNat + 8 ≤ 2^64
  aligned : v.toNat % 8 = 0

theorem Geometry.slot (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 64) (al : i%8 = 0) :
    Cell p b (field p b i) := by
  have d := g.workFit fit (by decide) al
  exact ⟨Geometry.inStack d.1,d.1,subvalid g.scratch d.1,d.2.2⟩

theorem Geometry.fieldNat (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 64) (al : i%8 = 0) :
    (field p b i).toNat = (b.work p).toNat + i := by
  have eq := (g.workFit (i := 0) (n := 8) (by decide) (by decide) (by decide)).2.1
  simp [field] at eq
  rw [(g.workFit fit (by decide) al).2.1,eq,Nat.add_assoc]

theorem Geometry.deposited (g : Geometry p b) (m : Bytes) (key v : Varint) (dst : Address)
    (cap : wordAt m (field p b 16) = 17) :
    Deposited p b m (deposit p b m key v dst) key v dst := by
  have := g.fieldNat (i := 0) (by decide) (by decide)
  have := g.fieldNat (i := 8) (by decide) (by decide)
  have := g.fieldNat (i := 16) (by decide) (by decide)
  have := g.fieldNat (i := 24) (by decide) (by decide)

  have id := (g.slot (i := 0) (by decide) (by decide)).write
  have val := (g.slot (i := 8) (by decide) (by decide)).write
  have cur := (g.slot (i := 24) (by decide) (by decide)).write
  unfold deposit
  refine ⟨?_,wordWritten _ _ _,?_,?_,?_,?_,?_⟩
  · rw [wordPreserved _ _ _ _ (by omega),wordWritten]
  · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),
      wordPreserved _ _ _ _ (by omega),cap]
  · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),wordWritten]
  · exact (Stable.write cur _ _).compose ((Stable.write id _ _).compose (Stable.write val _ _))
  · exact (SamePacket.store g (.inr cur) _ _).trans
      ((SamePacket.store g (.inr id) _ _).trans (SamePacket.store g (.inr val) _ _))
  · intro x hx
    have := hx.2
    rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),
      wordPreserved _ _ _ _ (by omega)]

theorem Served.keeps (h : Served p b m t key v) (g : Geometry p b) : Keeps p b m t := by
  intro x hx
  apply h.word g (a := x) (subvalid g.frameValid hx.1) hx.1.1
  have := hx.2
  rw [g.fieldNat (by decide) (by decide)]
  omega

theorem StackSame.word (h : StackSame p b m t) (g : Geometry p b) {x : Address}
    (cell : inside (b.stack p) x 8) : wordAt t x = wordAt m x := by
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have hit := Quic.HeapAlloc.Registered.offset_in g.stack cell hi
  have eq := Quic.HeapAlloc.Registered.offset_nat (subvalid g.stack cell) (d := i) (w := 1) hi (by decide)
  exact eq ▸ h _ hit

theorem StackSame.keeps (h : StackSame p b m t) (g : Geometry p b) : Keeps p b m t := by
  intro x hx
  apply h.word g
  have lo := hx.1
  have := g.fp_nat
  have := g.stack_nat
  have := g.below
  simp only [inside,Buffers.locals,Buffers.stack,writable] at *
  omega

theorem Geometry.x86Return (g : Geometry p b) (sz : p.stack = 8) :
    Cell p b (b.childSP p) ∧ (b.childSP p).toNat + 8 = (b.fp p).toNat := by
  have below := g.below
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.child_aligned
  have sub : inside (b.scratch p) (b.childSP p) 8 := by
    simp only [Buffers.scratch,writable,inside] at *
    omega
  unfold writable at below
  exact ⟨⟨Geometry.inStack sub,sub,subvalid g.scratch sub,by omega⟩,by omega⟩

theorem Deposited.link (h : Deposited p b m t key v dst) (g : Geometry p b)
    (sz : p.stack = 8) (ret : Address) :
    Deposited p b m (written t (b.childSP p) ret) key v dst := by
  obtain ⟨cell,addr⟩ := g.x86Return sz
  have := (g.workFit (i := 0) (n := 8) (by decide) (by decide) (by decide)).2.1
  have := (g.workFit (i := 8) (n := 8) (by decide) (by decide) (by decide)).2.1
  have := (g.workFit (i := 16) (n := 8) (by decide) (by decide) (by decide)).2.1
  have := (g.workFit (i := 24) (n := 8) (by decide) (by decide) (by decide)).2.1

  refine ⟨?_,?_,?_,?_,h.stable.compose (Stable.write cell.write _ _),
    h.packet.trans (SamePacket.store g (.inr cell.write) t ret),?_⟩
  · rw [wordPreserved _ _ _ _ (by omega),h.idWord]
  · rw [wordPreserved _ _ _ _ (by omega),h.valueWord]
  · rw [wordPreserved _ _ _ _ (by omega),h.available]
  · rw [wordPreserved _ _ _ _ (by omega),h.dest]
  · intro x hx
    have lo : (b.fp p).toNat ≤ x.toNat := hx.1.1
    rw [wordPreserved _ _ _ _ (by omega),h.keeps _ hx]

theorem Geometry.write_byte {prof : Profile} {p : Buffers} {v : Address} (g : Geometry prof p) {n : Nat}
    (allowed : writes prof p v n) {i : Nat} (lt : i < n) :
    Writable prof p (v + BitVec.ofNat 64 i) := by
  rcases allowed with output|state|stack
  · exact .inl (Quic.HeapAlloc.Registered.offset_in g.output output lt)
  · exact .inr (.inl (Quic.HeapAlloc.Registered.offset_in g.state state lt))
  · exact .inr (.inr (Quic.HeapAlloc.Registered.offset_in g.scratch stack lt))

end Quic.TPWrite.Registered
