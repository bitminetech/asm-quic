import Expected.QuicInitialKeysARM64Entry
import Expected.QuicInitialKeysARM64Child
import Expected.QuicInitialKeysMemory
namespace Quic.InitialKeys.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)

def Available (s t : State) :=
  t.sp = stack s ∧ reg t 0 = reg s 1 ∧ reg t 1 = reg s 0 ∧
  Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem t.mem ∧
  ∀ a, stackFree s a → t.mem.cells a = s.mem.cells a

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  childEnd : (childPC base).toNat + 460 ≤ 2^64
  childFree : ∀ i < 460, free s (offset (childPC base) i)
  copyExtent : (Quic.InitialDerive.ARM64.copyPC (childPC base)).toNat + 56 ≤ 2^64
  copyFree : ∀ i < 56, free s (offset (Quic.InitialDerive.ARM64.copyPC (childPC base)) i)
  resources : ∀ t, Available s t →
    Quic.InitialDerive.ARM64.HasImage (win os) (childPC base) t.mem ∧
    Quic.Copy.ARM64.HasImage (Quic.InitialDerive.ARM64.copyPC (childPC base)) t.mem ∧
    Quic.InitialDerive.ARM64.Grants os (childPC base) t

inductive Trace where
  | reject (path : List Event)
  | accept (before : List Event) (nested : Quic.InitialDerive.ARM64.Trace) (after : List Event)

def Route (os : OS) (base : Address) (s out : State) : Trace → Prop
  | .reject path => 20 < count s ∧ Path (win os) base s path out ∧ path.length = 20
  | .accept pre nested tail =>
    count s ≤ 20 ∧ ∃ a b, Path (win os) base s pre a ∧ pre.length = 16 ∧
      (Quic.InitialDerive.ARM64.Entry os (childPC base) a ∧
       Quic.InitialDerive.ARM64.Grants os (childPC base) a) ∧
      Quic.InitialDerive.ARM64.RunTo os (childPC base) a b nested ∧
      Path (win os) base b tail out ∧ tail.length = 8

def Run (os : OS) (base : Address) (s : State) (trace : Trace) :=
  ∃ out, Route os base s out trace ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
    Post (bottom s) 2000 (pointers base s) (count s) s.mem.read8 out.mem.read8 (reg out 0)

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry os base s ∧ Grants os base s →
    Entry os base t ∧ Grants os base t → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.InitialKeys.ARM64
