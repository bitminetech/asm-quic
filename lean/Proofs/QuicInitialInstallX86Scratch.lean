import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Copy
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}

theorem wordKept (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (start : i < 2144) (bound : k+8 ≤ 2144) (apart : i+n ≤ k ∨ k+8 ≤ i) :
    l.readSize .q (spot s k) = m.readSize .q (spot s k) := by
  apply read_word_unchanged
  intro q hq
  change l.read (atByte (atByte (bottom s) k) q) = m.read (atByte (atByte (bottom s) k) q)
  rw [plus]
  exact d.kept e.stack start (by omega) (by omega)


theorem scratch (e : Entry os base s) (h : Held base s t done) (len : done.length ≤ 96)
    (d : Delta (bottom s) i 8 t.mem.read m.read)
    (fit : i+8 ≤ 2088) (sep : i+8 ≤ 1968 ∨ 2064 ≤ i) :
    Stable s m ∧ Prepared (bottom s) 2144 (pointers base s) (count s)
      s.mem.read m.read (spot s 1968) done := by
  constructor
  · intro a ha
    refine (d a ?_).trans (h.stable a ha)
    rw [within,e.stack.index (by omega),e.low]
    have := e.stackLower
    rcases ha with f|saved
    · have := f.1;unfold stackFree outside at this;omega
    · omega
  · apply h.data.keep e.buffers e.stack (by decide) len
    · exact fun _ => d.outside e.stack (by omega) (by omega)
    · intro a hit
      apply d
      rw [within,e.stack.index (by decide)] at hit
      rw [within,e.stack.index (by omega)]
      omega

end Quic.InitialInstall.X86_64
