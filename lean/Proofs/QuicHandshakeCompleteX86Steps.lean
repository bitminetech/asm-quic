import Expected.QuicHandshakeCompleteX86Invocation
import Proofs.QuicHandshakeCompleteX86Fetch

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

theorem nextAt {base : Address} {s u t : Cpu} {events} (off : Nat) (i : Instr)
    (site : off ∈ x86Sites) (image : readsImage s.mem.read base x86Image)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i)
    (exec : step i s = u) (tail : Steps base events u t) :
    Steps base (observe base off s :: events) s t :=
  .wrapper site pc live (fetchAt base s off i image site decoded) (exec.symm ▸ tail)

theorem Steps.append {base : Address} {s u t : Cpu} {xs ys}
    (left : Steps base xs s u) (right : Steps base ys u t) : Steps base (xs ++ ys) s t := by
  induction left with
  | stop => exact right
  | wrapper site pc live fetch _ ih =>
    exact .wrapper site pc live fetch (ih right)

end Quic.HandshakeComplete.Machine.X86_64
