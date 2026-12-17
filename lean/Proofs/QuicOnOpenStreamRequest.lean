import Proofs.QuicOnOpenStreamSelection

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)

variable {p : Profile} {b : Buffers} {x : Input} {m n : Bytes} {v u w : Address}

theorem word_nat (eq : wordAt m v = w) : readLE m v.toNat 8 = w.toNat := by
  rw [← eq,wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact StreamDropRx.readLE_bound _ _ 8

def Staged (p : Profile) (b : Buffers) (x : Input) (mem : Bytes) :=
  StreamNew.decode (view mem (b.request p)) = x.request

theorem staged_words (first : wordAt m v = x.offset)
    (second : wordAt m u = BitVec.ofNat 64 noBlock)
    (third : wordAt m w = BitVec.ofNat 64 x.tag)
    (pos : u.toNat = v.toNat + 8) (last : w.toNat = v.toNat + 16) :
    StreamNew.decode (view m v) = x.request := by
  have bound : x.tag < 2^64 := StreamDropRx.readLE_bound _ _ 8
  unfold StreamNew.decode Input.request
  rw [read_view,read_view,read_view,Nat.add_zero,← pos,← last,word_nat first,
    word_nat second,word_nat third,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound]
  rfl

theorem staged_write (first : wordAt m v = x.offset)
    (pos : u.toNat = v.toNat + 8) (last : w.toNat = v.toNat + 16)
    (bytes : n = written (written m u (BitVec.ofNat 64 noBlock)) w (BitVec.ofNat 64 x.tag)) :
    StreamNew.decode (view n v) = x.request := by
  rw [bytes]
  apply staged_words (u := u) (w := w) _ _ (wordWritten _ _ _) pos last
  · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),first]
  · rw [wordPreserved _ _ _ _ (by omega),wordWritten]

theorem Staged.transfer (h : Staged p b x m)
    (eq : Mirror 24 (view n (b.request p)) (view m (b.request p))) : Staged p b x n := by
  unfold Staged at *
  rw [← h]
  unfold StreamNew.decode
  rw [eq.read 0 8 (by decide),eq.read 8 8 (by decide),eq.read 16 8 (by decide)]

def resources (g : Agrees b m x) (active : x.Active) (r : Staged p b x m) :
    StreamNew.Registered.Resources m (b.newBuffers p) := by
  refine ⟨x.layout,x.members,?_,?_⟩
  · change x.layout.base.table < b.extent
    rw [g.extent]
    exact g.valid.table_fit
  · change StreamNew.Input x.layout b.extent (view m b.state) (view m (b.request p)) x.members
    have mirror : Mirror x.extent (view m b.state) x.arena := by rw [← g.extent]; exact g.state
    rw [g.extent]
    exact mirror.staged g.valid active r

end Quic.OnOpenStream.Registered
