import Expected.QuicHpCoreMemory

namespace Quic.HpCore
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader)

def Post (low : Addr) (size : Nat) (p : Args) (before after : Reader) : Prop :=
  (∀ i : Fin 16, after (atByte p.mask i.val) = (expected p before)[i].toBitVec) ∧
  ∀ a, ¬within low size a → ¬within p.mask 16 a → after a = before a

def aesLimit : Nat := 4000000

end Quic.HpCore
