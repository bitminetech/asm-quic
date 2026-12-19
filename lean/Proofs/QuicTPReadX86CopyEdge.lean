import Proofs.QuicTPReadX86TokenExit
import Expected.QuicTPReadX86Copy
import Proofs.QuicTPReadCopyRoute
import Proofs.QuicCopyX86Baseline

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


open Quic.Copy.X86_64 (Executes observation)

private theorem copyPC (i : Instr) (s : Cpu) : (observation i s).fetch.address = s.rip := by
  unfold observation
  dsimp only
  split <;> first | rfl | split <;> rfl

private theorem firstCopy {entry dest : Address} {es fs : List Quic.Copy.X86_64.Event} {u : Cpu}
    (p : Executes entry es s t) (q : Executes entry fs s u)
    (left : t.rip = dest) (right : u.rip = dest)
    (before : ∀ ev ∈ es, ev.fetch.address ≠ dest)
    (other : ∀ ev ∈ fs, ev.fetch.address ≠ dest) : t = u := by
  induction p generalizing fs u with
  | stop =>
    cases q with
    | stop => rfl
    | next => exact (other _ List.mem_cons_self ((copyPC _ _).trans left)).elim
  | next live fetch _ ih =>
    cases q with
    | stop => exact (before _ List.mem_cons_self ((copyPC _ _).trans right)).elim
    | next _ read tail =>
      rw [fetch] at read
      cases read
      exact ih tail left right (fun _ h => before _ (List.mem_cons_of_mem _ h))
        (fun _ h => other _ (List.mem_cons_of_mem _ h))

theorem copyUnique {u : Cpu} (left : copyReturn a s t) (right : copyReturn a s u) : t = u := by
  obtain ⟨_,p,pc,first⟩ := left
  obtain ⟨_,r,ret,early⟩ := right
  exact firstCopy p r pc ret first early

end Quic.TPRead.X86_64
