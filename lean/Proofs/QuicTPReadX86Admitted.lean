import Expected.QuicTPReadX86Machine
import Proofs.QuicTPReadClaim
import Proofs.QuicTPReadX86Complete

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



private theorem toCode {p : Profile} {b : Buffers} {target resume : Address}
    (c : ComparisonImage p b target resume) : CIDCode p b target resume :=
  ⟨c.primary,c.tail,c.separate,c.primaryAway,c.tailAway,c.outside⟩

theorem imageFrame (h : Framed a s) : ImageFrame a s :=
  h

theorem Admitted.decode (e : Admitted l a) : DecoderGrant a :=
  ⟨e.decoder.code,e.decoder.apart,e.decoder.canonicalCode,fun s h => e.decoder.image s (imageFrame h)⟩

theorem Admitted.compare (e : Admitted l a) : CIDGrant a := by
  have h := e.comparison
  refine ⟨?_,fun s f => h.image s (imageFrame f),fun s f => h.tail s (imageFrame f),
    h.entry,h.mismatch,h.target,h.loop,h.exit⟩
  intro k
  exact toCode (h.code (cidOffset k + 5) (by cases k <;> decide))

theorem Admitted.copy (e : Admitted l a) : CopyGrant a :=
  ⟨e.token.code,fun s h => e.token.image s (imageFrame h),e.token.target⟩

end Quic.TPRead.X86_64
