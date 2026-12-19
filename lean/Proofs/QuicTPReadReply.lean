import Proofs.QuicTPReadNested

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)
open EthLib.Networking.Quic (Varint)

def replyBytes (p : Profile) (b : Buffers) (m : Bytes) (wire : Wire) :=
  decodedMemory wire m (fun w v => written (written m (arg p b 16) w) (arg p b 24) v)

structure Reply (p : Profile) (b : Buffers) (m t : Bytes) (cur last : Address) (wire : Wire) : Prop where
  args : Arguments p b m t cur last wire
  result : ∀ n rest, (Varint.decodeList wire).toOption = some (n,rest) →
    wordAt t (arg p b 16) = BitVec.ofNat 64 (width wire) ∧
    wordAt t (arg p b 24) = BitVec.ofNat 64 n.val

variable {p : Profile} {b : Buffers} {m t v : Bytes} {cur last : Address} {wire : Wire}

theorem Arguments.reply (h : Arguments p b m t cur last wire) (g : Geometry p b)
    (eq : v = replyBytes p b t wire) : Reply p b m v cur last wire := by
  rw [eq,replyBytes,decodedMemory]
  cases result : (Varint.decodeList wire).toOption with
  | none => exact ⟨h,fun _ _ bad => by rw [result] at bad;cases bad⟩
  | some pair =>
    obtain ⟨n,ys⟩ := pair
    have a := g.argNat (i := 8) (by decide)
    have c := g.argNat (i := 16) (by decide)
    have d := g.argNat (i := 24) (by decide)
    have f := g.argNat (i := 32) (by decide)
    have z := g.argNat (i := 40) (by decide)
    refine ⟨⟨(h.change.trans (g.argChange (by decide) _ _)).trans
      (g.argChange (by decide) _ _),?_,?_,?_⟩,?_⟩
    · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),h.src]
    · intro x86
      rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),h.stop x86]
    · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),h.size]
    · intro value rest same
      rw [result] at same
      cases same
      exact ⟨(wordPreserved _ _ _ _ (by omega)).trans (wordWritten _ _ _),wordWritten _ _ _⟩

end Quic.TPRead.Registered
