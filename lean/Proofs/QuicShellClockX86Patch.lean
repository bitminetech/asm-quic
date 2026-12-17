import Proofs.QuicShellClockX86Exit

import Proofs.QuicShellClockPatch

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def writer : Clock.Writer Mem where
  read m x := some (m.read x)
  write := Mem.write
  keep _ _ := True
  self _ := trivial
  trans _ _ _ _ _ := trivial
  frame _ _ _ := trivial
  atByte m x v := by simp [Mem.read,Mem.write]
  other m x y v h := by simp [Mem.read,Mem.write,Ne.symm h]

theorem installBytes (m : Mem) (d : Region) (xs : ShellClock.Bytes) (h : d.Valid)
    (fit : xs.length ≤ d.size) :
    ∃ t, MemoryFrame (Clock.touched d (.delivered xs)) m t ∧
      ∀ i (hi : i < xs.length), t.read (plus d.base i) = xs[i] := by
  obtain ⟨t,keep,value,out⟩ := writer.install m xs (plus d.base) (Clock.distinctDest h fit)
  have frame : ∀ x, ¬ Clock.touched d (.delivered xs) x → t.read x = m.read x := by
    intro x away
    exact Option.some.inj (out x (fun i hi eq => away (eq.symm ▸ Clock.insideDest h fit i hi)))
  exact ⟨t,frame,fun i hi => Option.some.inj (value i hi)⟩

end Quic.ShellTime.X86_64
