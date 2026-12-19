import Proofs.QuicCryptoOutRecorded
import Proofs.QuicCryptoOutFields

namespace Quic.CryptoOut.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
attribute [local irreducible] Input.used HeapAlloc.readLE

variable {p : Profile} {b : Buffers} {m n orig : Bytes} {i : Nat} {x : Input}

def buffer (b : Buffers) (x : Input) :=
  b.state + BitVec.ofNat 64 x.destination + BitVec.ofNat 64 x.queued

def cursor (v : Address) (i : Nat) := v + BitVec.ofNat 64 i

def copied (x : Input) (i : Nat) :=
  append (recorded x) x.msg x.destination x.queued i

theorem copiedZero (x : Input) : copied x 0 = recorded x := by
  funext i
  unfold copied append
  exact if_neg (by omega)

structure Window (b : Buffers) (x : Input) : Prop where
  source : x.request.count ≤ b.msgSize
  space : x.destination + x.queued + x.request.count ≤ b.extent
  count : x.request.count ≤ 4080
  total : x.queued + x.request.count ≤ 4080

theorem Agrees.window (a : Agrees b orig x) (go : x.Proceed) : Window b x := by
  obtain ⟨v⟩ := a.valid
  have hi : x.destination + 4080 ≤ x.size := (Input.safe v go).bound
  have total : x.queued + x.request.count ≤ 4080 := (x.enough_iff.mp go.1).2
  exact ⟨by rw [a.size];exact v.fits,by rw [a.extent];omega,go.1.1,total⟩

theorem Window.byte (w : Window b x) (g : Geometry p b) (hi : i < x.request.count) :
    inside b.arena (cursor (buffer b x) i) 1 ∧
    (cursor (buffer b x) i).toNat = b.state.toNat + (x.destination + x.queued + i) := by
  have lt : x.destination + x.queued + i + 1 ≤ b.extent := by have := w.space;omega
  have eq : cursor (buffer b x) i = b.state + BitVec.ofNat 64 (x.destination + x.queued + i) := by
    simp only [cursor,buffer,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq]
  exact ⟨inside_offset g.state lt (by decide), offset_nat g.state lt (by decide)⟩

theorem Window.sourceAt (w : Window b x) (g : Geometry p b) (hi : i < x.request.count) :
    inside b.source (cursor b.msg i) 1 ∧ (cursor b.msg i).toNat = b.msg.toNat + i :=
  ⟨g.sourceAt (Nat.lt_of_lt_of_le hi w.source),
    TlsAppend.offset_nat g.sourceValid (Nat.lt_of_lt_of_le hi w.source)⟩

theorem Agrees.sourceByte (a : Agrees b orig x) (g : Geometry p b)
    (go : x.Proceed) (hi : i < x.request.count)
    (frame : ∀ v, untouched p b v → m v.toNat = orig v.toNat) :
    m (cursor b.msg i).toNat = x.msg i := by
  have w := a.window go
  rw [(w.sourceAt g hi).2]
  exact sourceMirror g a frame i (Nat.lt_of_lt_of_le hi w.source)

theorem recordedWord {d : Nat} (before : d+8 ≤ x.request.transcript) :
    readLE (recorded x) d 8 = readLE x.prepared d 8 := by
  rw [recorded,untouchedWord _ _ _ _ (.inr before)]
  apply StreamDropRx.readLE_agree
  intro j hj
  unfold append
  exact if_neg (by omega)

theorem Agrees.recordedWords (a : Agrees b orig x) (g : Geometry p b) (go : x.Proceed)
    (data : Mirror b.extent (view m b.state) (recorded x)) :
    Word p b m (b.state + BitVec.ofNat 64 x.request.slot) (BitVec.ofNat 64 x.destination) ∧
    Word p b m (b.state + BitVec.ofNat 64 x.request.slot + 8) (BitVec.ofNat 64 x.queued) := by
  obtain ⟨v⟩ := a.valid
  have sz : x.size ≤ 2^64 := by
    have ok : b.state.toNat + b.extent ≤ 2^64 := g.state
    rw [←a.extent];omega
  have gap := (fields v.layout).2.1
  obtain ⟨lo,hi,_⟩ := a.slots g
  obtain ⟨first,second,_⟩ := Input.preparedFields v go sz
  have al := v.layout.slotAligned
  have h := arenaWord g data lo.span al
  have k := arenaWord g data hi.span (by omega)
  rw [recordedWord (by omega),first] at h
  rw [recordedWord (by omega),second,BitVec.ofNat_add,←BitVec.add_assoc] at k
  exact ⟨h,k⟩

theorem Agrees.publish (a : Agrees b orig x) (g : Geometry p b) (go : x.Proceed)
    (data : Mirror b.extent (view m b.state) (copied x x.request.count))
    (mem : n = written m (b.state + BitVec.ofNat 64 x.request.slot + 8)
      (BitVec.ofNat 64 (x.queued + x.request.count))) :
    Mirror b.extent (view n b.state) x.answer.state ∧ StackSame p b m n := by
  rw [Input.accepted go]
  exact (a.slots g).2.1.store g data (Nat.lt_of_le_of_lt (a.window go).total (by decide)) mem

end Quic.CryptoOut.Registered
