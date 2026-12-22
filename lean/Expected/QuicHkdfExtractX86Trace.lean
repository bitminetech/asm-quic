import Models.AsmCrypto.X86HMACSHA256

namespace Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64

structure Grants where
  read : Val → Prop
  write : Val → Prop
  execute : Val → Prop

def Authorized (g : Grants) (e : Event) : Prop :=
  (∀ p, (∃ j < e.2.1.len, p = e.1 + BitVec.ofNat 64 j) → canonical p = true ∧ g.execute p) ∧
  (∀ a ∈ e.2.2, ∀ p, (∃ j < a.bytes, p = a.address + BitVec.ofNat 64 j) →
    canonical p = true ∧ if a.write then g.write p else g.read p)

inductive Run (base : Val) (g : Grants) : Cpu → List Event → Cpu → Prop where
  | nil (s) : Run base g s [] s
  | step {r : Routine} {s out : Cpu} {i : Instr} {data : List DataAccess} {tail}
      (body : r ∈ localBodies)
      (fetch : r.fetch (decodeAt r) Instr.len (routineAddress base r) s.rip s.mem.read = some i)
      (live : s.ms = none) (forward : s.flags.df = false)
      (observe : localAccesses s i = some data)
      (access : Authorized g (s.rip,i,data))
      (rest : Run base g (X86.step i s) tail out) :
      Run base g s ((s.rip,i,data) :: tail) out
  | sha {s mid out : Cpu} {events tail}
      (hash : ObservedExecution (shaAddress base) s events mid)
      (ret : returnAt (shaAddress base) events.length s = some mid)
      (access : ∀ e ∈ events, Authorized g e)
      (rest : Run base g mid tail out) :
      Run base g s (events ++ tail) out

end Quic.HkdfExtract.X86_64
