import Proofs.QuicCertExtsRISCV64Match

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def tryLog (b : Buffers)  (d : Target) (j old : Nat) (xs ys : Key) :=
  let test := (rowEndLog b ++ rowLog b j) ++ skipLengthLog b
  if xs.length = d.width then (test ++ pointLog b) ++ compareLog b d old 0 xs ys else test

theorem tryBound (b : Buffers)  (d : Target) (j old : Nat) (xs ys : Key) :
    (tryLog b d j old xs ys).length ≤ 11 + 7*d.width := by
  have e : (rowEndLog b).length = 1 := rfl
  have r : (rowLog b j).length = 3 := rfl
  have s : (skipLengthLog b).length = 1 := rfl
  have p : (pointLog b).length = 3 := rfl
  have c := compareBound b d old 0 xs ys
  unfold tryLog
  dsimp only
  split <;> simp only [List.length_append] <;> omega

variable {xs ys : Key}

theorem tryRow (e : Loaded load a) (c : Searching a s 248 d j)
    (recorded : Recorded .linuxRV a.b (original a) (bytes a s) j old xs)
    (data : Series a.b (original a) d.pos ys) (len : ys.length = d.width)
    (insideTable : j < d.count) (cap : d.count ≤ 292) (lim : d.width ≤ 2048) :
    ∃ t, Runs a (tryLog a.b d j old xs ys) s t ∧
      Scoped .linuxRV a.b (tryLog a.b d j old xs ys) ∧ bytes a t = bytes a s ∧
      (if ys = xs then Live a t 562 else Searching a t 248 d (j+1)) := by
  have slot : j < 292 := by omega
  obtain ⟨u,edge,eq1,more⟩ := rowEnd e c (Nat.le_of_lt insideTable) cap
  rw [if_neg (Nat.ne_of_lt insideTable)] at more
  obtain ⟨v,read,eq2,selected⟩ := readRow e more slot (old := old) (len := xs.length)
    (by rw [eq1];exact recorded.first) (by rw [eq1];exact recorded.size)
  obtain ⟨w,size,eq3,after⟩ := skipLength e selected recorded.bound lim
  have path := (edge.append read).append size
  have sc := ((rowEndScope e).append (rowScope e slot)).append (skipLengthScope e)
  have mem := eq3.trans (eq2.trans eq1)
  unfold tryLog
  dsimp only
  by_cases eq : xs.length = d.width
  · rw [if_pos eq]
    rw [if_neg (show ¬xs.length ≠ d.width from fun ne => ne eq)] at after
    obtain ⟨q,start,eq4,comp⟩ := point e after
    have nonempty : xs ≠ [] := by
      intro h
      have := recorded.pos;rw [h] at this;contradiction
    have pc : comparePC xs = 274 := by rw [comparePC,if_neg nonempty]
    rw [←pc] at comp
    obtain ⟨t,run,scope,last,out⟩ := compareKeys e (xs := xs) (ys := ys) comp recorded.series data
      (eq.trans len.symm) (by omega) lim
    simp only [eq_comm (a := ys) (b := xs)]
    exact ⟨t,(path.append start).append run,(sc.append (pointScope e)).append scope,
      last.trans (eq4.trans mem),out⟩
  · rw [if_neg eq]
    rw [if_pos eq] at after
    have ne : ys ≠ xs := fun h => eq (h ▸ len)
    simp only [ne,if_false]
    exact ⟨w,path,sc,mem,after.search⟩

end Quic.CertExts.RISCV64
