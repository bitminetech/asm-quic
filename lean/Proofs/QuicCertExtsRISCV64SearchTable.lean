import Proofs.QuicCertExtsRISCV64TryRow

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

def tableLog (b : Buffers)  (d : Target) (ys : Key) (j : Nat) : Directory → List Event
  | [] => rowEndLog b
  | (old,xs)::rows =>
    let read := tryLog b d j old xs ys
    if ys = xs then read else read ++ tableLog b d ys (j+1) rows

theorem tableBound (b : Buffers)  (d : Target) (ys : Key) (j : Nat) (rows : Directory) :
    (tableLog b d ys j rows).length ≤ (11+7*d.width)*rows.length + 2 := by
  induction rows generalizing j with
  | nil =>
    have finish : (rowEndLog b).length = 1 := rfl
    rw [tableLog,finish];simp
  | cons head rows ih =>
    obtain ⟨old,xs⟩ := head
    have rest := ih (j+1)
    have first := tryBound b d j old xs ys
    rw [tableLog,List.length_cons,Nat.mul_succ]
    split
    · omega
    · rw [List.length_append];omega

theorem searchTable (e : Loaded load a) {rows : Directory} {ys : Key}
    (c : Searching a s 248 d j)
    (table : RecordedRows .linuxRV a.b (original a) (bytes a s) j rows)
    (data : Series a.b (original a) d.pos ys) (len : ys.length = d.width)
    (size : j + rows.length = d.count) (cap : d.count ≤ 292) (lim : d.width ≤ 2048) :
    ∃ t, Runs a (tableLog a.b d ys j rows) s t ∧
      Scoped .linuxRV a.b (tableLog a.b d ys j rows) ∧ bytes a t = bytes a s ∧
      (if ys ∈ rows.map Prod.snd then Live a t 562 else Lookup a t 302 d) := by
  induction rows generalizing s j with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    obtain ⟨t,run,eq,out⟩ := rowEnd e c (Nat.le_of_eq size) cap
    rw [if_pos size] at out
    simp only [tableLog,List.map_nil,List.not_mem_nil,if_false]
    exact ⟨t,run,rowEndScope e,eq,out.lookup⟩
  | cons head rows ih =>
    obtain ⟨old,xs⟩ := head
    rw [List.length_cons] at size
    obtain ⟨u,path,scope,same,after⟩ := tryRow e c table.head data len (by omega) cap lim
    rw [tableLog]
    by_cases eq : ys = xs
    · simp only [List.map_cons,List.mem_cons,eq,true_or,if_true] at after path scope ⊢
      exact ⟨u,path,scope,same,after⟩
    · simp only [List.map_cons,List.mem_cons,eq,false_or,if_false] at after ⊢
      have tail := table.tail
      rw [←same] at tail
      obtain ⟨t,run,ok,mem,out⟩ := ih after tail (by omega)
      exact ⟨t,path.append run,scope.append ok,mem.trans same,out⟩

def searchLog (b : Buffers)  (d : Target) (ys : Key) (rows : Directory) :=
  startRowsLog b ++ tableLog b d ys 0 rows

theorem searchBound (b : Buffers)  (d : Target) (ys : Key) (rows : Directory)
    (cap : rows.length ≤ 292) :
    (searchLog b d ys rows).length ≤ 3216 + 2044*d.width := by
  have lit : (startRowsLog b).length = 1 := rfl
  have bound := tableBound b d ys 0 rows
  have := Nat.mul_le_mul_left (11+7*d.width) cap
  rw [searchLog,List.length_append];omega

theorem search (e : Loaded load a) {rows : Directory} {ys : Key} {seen : List Key}
    (c : Scanned a s d.pos d.width d.stop d.count d.suffix)
    (tab : Table .linuxRV a.b (original a) (bytes a s) seen)
    (recorded : Locations .linuxRV a.b (bytes a s) rows) (keys : rows.map Prod.snd = seen)
    (data : Series a.b (original a) d.pos ys) (len : ys.length = d.width)
    (size : seen.length = d.count) (cap : d.count ≤ 292) (lim : d.width ≤ 2048) :
    ∃ t, Runs a (searchLog a.b d ys rows) s t ∧
      Scoped .linuxRV a.b (searchLog a.b d ys rows) ∧ Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      (if ys ∈ seen then Live a t 562 else Lookup a t 302 d) := by
  obtain ⟨u,init,work,ready⟩ := startRows e (d := d) c
  have table := (recorded.work work).recorded keys (tab.below work (by omega))
  have count : 0 + rows.length = d.count := by rw [←size,←keys,List.length_map,Nat.zero_add]
  obtain ⟨t,path,scope,mem,answer⟩ := searchTable e ready table data len count cap lim
  rw [keys] at answer
  rw [←mem] at work
  exact ⟨t,init.append path,(startRowsScope e).append scope,work,answer⟩

end Quic.CertExts.RISCV64
