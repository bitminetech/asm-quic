import Proofs.QuicCertExtsARM64TryRow

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def tableLog (b : Buffers) (os : OS) (d : Target) (ys : Key) (j : Nat) : Directory → List Event
  | [] => rowEndLog b
  | (old,xs)::rows =>
    let read := tryLog b os d j old xs ys
    if ys = xs then read else read ++ tableLog b os d ys (j+1) rows

theorem tableBound (b : Buffers) (os : OS) (d : Target) (ys : Key) (j : Nat) (rows : Directory) :
    (tableLog b os d ys j rows).length ≤ (11+7*d.width)*rows.length + 2 := by
  induction rows generalizing j with
  | nil =>
    have finish : (rowEndLog b).length = 2 := rfl
    rw [tableLog,finish];simp
  | cons head rows ih =>
    obtain ⟨old,xs⟩ := head
    have rest := ih (j+1)
    have first := tryBound b os d j old xs ys
    rw [tableLog,List.length_cons,Nat.mul_succ]
    split
    · omega
    · rw [List.length_append];omega

theorem searchTable (e : Loaded load a) {rows : Directory} {ys : Key}
    (c : Searching a s 320 d j)
    (table : RecordedRows os.profile a.b (original a) (bytes s.mem) j rows)
    (data : Series a.b (original a) d.pos ys) (len : ys.length = d.width)
    (size : j + rows.length = d.count) (cap : d.count ≤ 292) (lim : d.width ≤ 2048) :
    ∃ t, Runs a (tableLog a.b os d ys j rows) s t ∧
      Scoped os.profile a.b (tableLog a.b os d ys j rows) ∧ bytes t.mem = bytes s.mem ∧
      (if ys ∈ rows.map Prod.snd then Live a t 728 else Lookup a t 392 d) := by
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

def searchLog (b : Buffers) (os : OS) (d : Target) (ys : Key) (rows : Directory) :=
  startRowsLog b ++ tableLog b os d ys 0 rows

theorem searchBound (b : Buffers) (os : OS) (d : Target) (ys : Key) (rows : Directory)
    (cap : rows.length ≤ 292) :
    (searchLog b os d ys rows).length ≤ 3216 + 2044*d.width := by
  have lit : (startRowsLog b).length = 1 := rfl
  have bound := tableBound b os d ys 0 rows
  have := Nat.mul_le_mul_left (11+7*d.width) cap
  rw [searchLog,List.length_append];omega

theorem search (e : Loaded load a) {rows : Directory} {ys : Key} {seen : List Key}
    (c : Scanned a s d.pos d.width d.stop d.count d.suffix)
    (tab : Table os.profile a.b (original a) (bytes s.mem) seen)
    (recorded : Locations os.profile a.b (bytes s.mem) rows) (keys : rows.map Prod.snd = seen)
    (data : Series a.b (original a) d.pos ys) (len : ys.length = d.width)
    (size : seen.length = d.count) (cap : d.count ≤ 292) (lim : d.width ≤ 2048) :
    ∃ t, Runs a (searchLog a.b os d ys rows) s t ∧
      Scoped os.profile a.b (searchLog a.b os d ys rows) ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      (if ys ∈ seen then Live a t 728 else Lookup a t 392 d) := by
  obtain ⟨u,init,work,ready⟩ := startRows e (d := d) c
  have table := (recorded.work work).recorded keys (tab.below work (by omega))
  have count : 0 + rows.length = d.count := by rw [←size,←keys,List.length_map,Nat.zero_add]
  obtain ⟨t,path,scope,mem,answer⟩ := searchTable e ready table data len count cap lim
  rw [keys] at answer
  rw [←mem] at work
  exact ⟨t,init.append path,(startRowsScope e).append scope,work,answer⟩

end Quic.CertExts.ARM64
