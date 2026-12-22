import Expected.QuicStreamAdvanceARM64Memory
import Expected.QuicRandomARM64Hash
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



def saves (s : State) : Nat → Memory
  | 0 => s.mem
  | n+1 =>
    let i := if n = 0 then 29 else 17+2*n
    ((saves s n).write64 (slotAddr (stack s) (2*n)) (reg s (BitVec.ofNat 5 i))).write64
      (slotAddr (stack s) (2*n+1)) (reg s (BitVec.ofNat 5 (i+1)))

def protectedAt (s : State) (p : Address) :=
  free s p ∨ (s.sp.toNat-112 ≤ p.toNat ∧ p.toNat < s.sp.toNat-16)

structure Stable (s : State) (m : Memory) : Prop where
  keep : Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem m
  frame : ∀ p, protectedAt s p → other s p → away s p → m.cells p = (saves s 6).cells p

structure Head (base : Address) (s : State) (off n : Nat) (t : State) : Prop where
  pc : t.pc = base+40
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  cursor : reg t 20 = offset (dst s) off
  count : reg t 21 = BitVec.ofNat 64 n
  extent : off+n = size s
  stable : Stable s t.mem

structure Round where
  input : List Event
  sha : List Crypto.ARM64.Imported.InstructionObservation
  selectPath : List Event
  copy : Option (List Quic.Copy.ARM64.Event)
  resume : List Event

def Transfer (base : Address) (log : Option (List Quic.Copy.ARM64.Event)) (s t : State) :=
  match log with
  | none => s = t
  | some events => Quic.Copy.ARM64.Executes (copyPC base) events s t ∧ events.length ≤ 166

def Pass (base delta : Address) (t : State) (log : Round) (u : State) :=
  ∃ a b c d, Path base delta t log.input a ∧ log.input.length = 18 ∧
    HashRun (shaPC base delta) a log.sha b ∧
    Path base delta b log.selectPath c ∧ log.selectPath.length ≤ 176 ∧
    Transfer base log.copy c d ∧ Path base delta d log.resume u ∧ log.resume.length ≤ 4

def model (base delta : Address) (s : State) : Loop State Round where
  key := collect s.mem.read8 (key s) 32
  count t := t.mem.read64 (counter s)
  byte t i := UInt8.ofBitVec (t.mem.read8 (offset (dst s) i))
  head := Head base s
  pass := Pass base delta

def Run (base delta : Address) (s : State) (before : List Event) (rounds : List Round) (after : List Event) :=
  ∃ a b out, Path base delta s before a ∧ before.length = 10 ∧
    (model base delta s).Runs a rounds b ∧ rounds.length = (size s+31)/32 ∧
    Path base delta b after out ∧ after.length = 9 ∧
    out.pc = reg s 30 ∧ out.status = .Running ∧ out.sp = s.sp ∧
    (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
    Effect s.mem.read8 out.mem.read8 s.mem.read64 out.mem.read64 (key s) (dst s) (size s) ∧
    (∀ p, clearAt s p → out.mem.cells p = s.mem.cells p)

def EqualAt (base delta : Address) :=
  ∀ s t, Entry base delta s → Entry base delta t → Public s t →
    ∃ before body after, Run base delta s before body after ∧ Run base delta t before body after

end Quic.Random.ARM64
