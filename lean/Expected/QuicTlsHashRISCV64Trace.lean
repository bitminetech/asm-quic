import Expected.QuicTlsHashRISCV64

noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive WordAccess where
  | read (address : Address)
  | write (address : Address)
  deriving DecidableEq

structure Observation where
  pc : Address
  nextPC : Address
  width : Nat
  access : Option WordAccess
  deriving DecidableEq

/-- Architectural instruction fetch and eight-byte stack access, projected
from the actual decoded instruction and its source state. -/
def observe (site : Site) (s t : RAMMachine) : Observation :=
  ⟨(s.regs.get? .PC).getD 0, (t.regs.get? .PC).getD 0, site.encoding.width,
    match site.scalar with
    | .LOAD (imm, .Regidx 2, _, false, 8) => some (.read (stackPointer s + imm.signExtend 64))
    | .STORE (imm, _, .Regidx 2, 8) => some (.write (stackPointer s + imm.signExtend 64))
    | _ => none⟩

inductive ObservedReplay (profile : LinkProfile) (base : Address) :
    RAMMachine → List Observation → RAMMachine → Prop where
  | done (s) : ObservedReplay profile base s [] s
  | step {s t u : RAMMachine} {event : Observation} {trace : List Observation}
      (site : Site) (member : site ∈ sites profile)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded execute site.encoding.width site.instr).run s = .ok true t)
      (observed : observe site s t = event)
      (rest : ObservedReplay profile base t trace u) :
      ObservedReplay profile base s (event :: trace) u

def stackSaveTrace (base frame : Address) : Nat → List Observation
  | 0 => [⟨base, base + 2, 2, none⟩]
  | n + 1 => stackSaveTrace base frame n ++
      [⟨base + BitVec.ofNat 64 (2 + 2*n), base + BitVec.ofNat 64 (2 + 2*(n+1)), 2,
        some (.write (frame + BitVec.ofNat 64 (8*n)))⟩]

def callTrace (profile : LinkProfile) (base : Address) : List Observation :=
  [⟨base + 28, base + 32, 4, none⟩, ⟨base + 32, base + 36, 4, none⟩,
   ⟨base + 36, target profile base, 4, none⟩]

def stackRestoreTrace (base frame : Address) : Nat → List Observation
  | 0 => []
  | n + 1 => stackRestoreTrace base frame n ++
      [⟨base + BitVec.ofNat 64 (40 + 2*n), base + BitVec.ofNat 64 (40 + 2*(n+1)), 2,
        some (.read (frame + BitVec.ofNat 64 (8*n)))⟩]

def returnTrace (base returnPC : Address) : List Observation :=
  [⟨base + 66, base + 68, 2, none⟩, ⟨base + 68, returnPC, 2, none⟩]

def PublicEquivalent (a b : RAMMachine) : Prop :=
  a.regs.get? .PC = b.regs.get? .PC ∧ stackPointer a = stackPointer b ∧
    tlsPointer a = tlsPointer b ∧ link a = link b

def CallerTraceExpected : Prop :=
  ∀ p profile base a b, EntryConditions p profile base a → EntryConditions p profile base b →
    PublicEquivalent a b →
    ∀ c d, Replay profile base a 17 c → Replay profile base b 17 d →
      ∀ c' d', ShaReturn p c c' → ShaReturn p d d' →
        ∃ pre post outA outB,
          ObservedReplay profile base a pre c ∧ ObservedReplay profile base b pre d ∧ pre.length = 17 ∧
          ObservedReplay profile base c' post outA ∧ ObservedReplay profile base d' post outB ∧ post.length = 15

end Quic.TlsHash.RISCV64
