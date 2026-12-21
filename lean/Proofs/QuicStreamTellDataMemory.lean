import Proofs.QuicStreamTellMoved

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid submem written wordAt)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
set_option maxHeartbeats 1500000

def dataHeader (b : Buffers) (m : Bytes) (q : Request) (count n : Nat) :=
  written (written (posted b m 7 count (dataBytes n)) (actionRecord b count+16) q.stream)
    (actionRecord b count+24) (BitVec.ofNat 64 n)

def dataMemory (b : Buffers) (m : Bytes) (q : Request) (count n : Nat) (x : Segment) :=
  copiedBytes (dataMove b count x) n (dataHeader b m q count n)

def dataPrefix (q : Request) (n : Nat) :=
  Notice.le (BitVec.ofNat 64 (dataBytes n)) ++ Notice.le 7 ++
    Notice.le q.stream ++ Notice.le (BitVec.ofNat 64 n)

variable {b : Buffers} {p : Profile} {m t : Bytes} {q : Request} {x : Segment}
    {count n : Nat}

@[simp] theorem dataPrefixLength (q : Request) (n : Nat) :
    (dataPrefix q n).length = 32 := by simp [dataPrefix]

theorem dataFit (n : Nat) : 32 + n ≤ dataBytes n := by unfold dataBytes;omega

theorem ListReady.lengthField (data : ListReady b m count (dataBytes n)) (g : Geometry p b) :
    HeapFree.Registered.inside b.list (actionRecord b count+24) 8 ∧
    (actionRecord b count+24).toNat % 8 = 0 := by
  obtain ⟨dst,al⟩ := data.record g
  exact recordField (d := 24) g dst al (by have := dataFit n;omega) (by decide)

theorem ListReady.dataDst (data : ListReady b m count (dataBytes n)) (g : Geometry p b) (x : Segment)
    (pos : 0 < n) :
    (dataMove b count x).dst.toNat = (actionRecord b count).toNat + 32 :=
  offset_nat (subvalid g.list (data.record g).1) (dataFit n) pos

theorem BlockSpan.dataSrc (span : BlockSpan b x) (g : Geometry p b) (count : Nat)
    (pos : 0 < x.data.length) :
    (dataMove b count x).src.toNat = b.arena.toNat+(x.block+24) := by
  have eq : (dataMove b count x).src.toNat = (blockPtr b x).toNat + 24 :=
    offset_nat (subvalid g.state (span.valid g)) (d := 24) (Nat.le_refl _) pos
  rw [eq,span.addr g,Nat.add_assoc]

theorem ListReady.headerFrame (data : ListReady b m count (dataBytes n)) (g : Geometry p b) (q : Request) :
    Emission b m (dataHeader b m q count n) count (dataBytes n) := by
  have := dataFit n
  have h := data.putField g (d := 16) (by omega) (data.emit g 7) q.stream
  exact data.putField g (d := 24) (by omega) h _

theorem ListReady.dataFrame (data : ListReady b m count (dataBytes n)) (g : Geometry p b)
    (q : Request) (x : Segment) (pos : 0 < n) :
    Emission b m (dataMemory b m q count n x) count (dataBytes n) := by
  have em := data.headerFrame g q
  have dst := data.dataDst g x pos
  rw [data.position g] at dst
  have fit := dataFit n
  refine ⟨em.enough,?_,?_⟩
  · refine (sameWord (subvalid g.list (g.headerRead (d := 16) (by decide)))
      (v := b.actions+16) ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans em.used
    intro v hv
    have addr := offset_nat (subvalid g.list g.headerInside) (d := 16) (w := 8)
      (by dsimp;decide) (by decide)
    dsimp only at addr
    simp only [Region.Contains] at hv
    exact if_neg (by omega)
  · intro i lo hi
    exact (if_neg (by omega) : dataMemory b m q count n x i = dataHeader b m q count n i).trans
      (em.outside i lo hi)

theorem ListReady.prefix (data : ListReady b m count (dataBytes n)) (g : Geometry p b)
    (q : Request) (x : Segment) (pos : 0 < n) :
    byteRun (dataMemory b m q count n x) (actionRecord b count).toNat (dataPrefix q n) := by
  have fit := dataFit n
  have h1 := (data.header g 7).word (v := actionRecord b count + BitVec.ofNat 64 16) q.stream
    (by rw [data.atField g (by omega)];simp)
  have h2 : byteRun (dataHeader b m q count n) (actionRecord b count).toNat (dataPrefix q n) :=
    h1.word (v := actionRecord b count + BitVec.ofNat 64 24) (BitVec.ofNat 64 n)
      (by rw [data.atField g (by omega)];simp)
  apply h2.keep
  intro i _ hi
  rw [dataPrefixLength] at hi
  have := data.dataDst g x pos
  exact if_neg (by omega)

end Quic.StreamTell.Registered
