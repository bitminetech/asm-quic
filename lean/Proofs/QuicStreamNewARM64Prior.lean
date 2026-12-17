import Proofs.QuicStreamNewARM64Limits

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def creditLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 172, 4, [(.read, ptr p l.base.conn + 2064, 8)]⟩,
   ⟨p.entry + 176, 4, [(.read, ptr p l.base.conn + 2072, 8)]⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, [(.write, ptr p (l.base.slot i) + 120, 8)]⟩]

theorem credit_field (e : Loaded load a) (k : Building a i 7 s 172)
    (test : ConditionHolds .EQ s.pstate = (StreamNew.decode (request a)).pending) :
    ∃ t, Runs a (creditLog (buffers a) a.input.layout i) s t ∧
      Building a i 8 t 188 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p43 := c.atPC (off := 172) k.pc
  have limit43 := room.connection
  have fit43 : a.input.layout.base.conn + 2064 + 8 ≤ (buffers a).extent := by omega
  have read43 := c.read e fit43
  rw [k.before (by omega)] at read43
  have addr43 : ptr (buffers a) a.input.layout.base.conn + 2064 = ptr (buffers a) (a.input.layout.base.conn + 2064) := ptr_add _ _ 2064
  have limit44 := room.connection
  have fit44 : a.input.layout.base.conn + 2072 + 8 ≤ (buffers a).extent := by omega
  have read44 := c.read e fit44
  rw [k.before (by omega)] at read44
  have addr44 : ptr (buffers a) a.input.layout.base.conn + 2072 = ptr (buffers a) (a.input.layout.base.conn + 2072) := ptr_add _ _ 2072
  have base43 := k.conn
  let u44 := opf9440a69 s
  have r43 := site43 e p43 (by rw [base43,addr43]; exact c.frame.read e _ _ (.inl (e.geometry.state fit43 (by decide))))
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have base44 : reg u44 19 = ptr (buffers a) a.input.layout.base.conn := k.conn
  let u45 := opf9440e6a u44
  have r44 := site44 e p44 (by rw [base44,addr44]; exact c.frame.read e _ _ (.inl (e.geometry.state fit44 (by decide))))
  have p45 : At a u45 180 := by
    refine ⟨?_,c.live,c.frame⟩
    change u44.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := op9a890149 u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,c.live,c.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 120 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u46 22 + 120 = ptr (buffers a) ((a.input.layout.base.slot i) + 120) := by
    have eq : reg u46 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 120
  have grant : inside (buffers a).stateRegion (reg u46 22 + 120) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u46 9 = BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a))) := by
    change (if ConditionHolds .EQ s.pstate then s.mem.read64 (reg s 19+2072)
      else s.mem.read64 (reg s 19+2064)) = _
    rw [test,k.conn,addr43,addr44,read43,read44]
    unfold credit
    cases (StreamNew.decode (request a)).pending <;> rfl
  let u47 := opf9003ec9 u46
  have r46 := site46 e p46 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u47) (w := reg u46 9) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : credit a.input.layout (original a) (StreamNew.decode (request a)) < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u47) fitW bound mem
  have p47 : At a u47 188 := by
    refine ⟨?_,c.live,f⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have path := (((r43.append r44).append r45).append r46)
  have storeAddr : reg u46 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append,base43,base44] at path
  exact ⟨u47,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p47.pc,k.conn,k.slot⟩⟩

def priorLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 188, 4, [(.read, ptr p l.base.conn + 2184, 8)]⟩,
   ⟨p.entry + 192, 4, [(.write, ptr p (l.base.slot i) + 24, 8)]⟩]

theorem prior_field (e : Loaded load a) (k : Building a i 8 s 188) :
    ∃ t, Runs a (priorLog (buffers a) a.input.layout i) s t ∧
      Building a i 9 t 196 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p47 := c.atPC (off := 188) k.pc
  have limit47 := room.connection
  have fit47 : a.input.layout.base.conn + 2184 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fit47
  rw [k.before (by omega)] at read
  have addr : ptr (buffers a) a.input.layout.base.conn + 2184 = ptr (buffers a) (a.input.layout.base.conn + 2184) := ptr_add _ _ 2184
  let u48 := opf9444669 s
  have r47 := site47 e p47 (by rw [k.conn,addr]; exact c.frame.read e _ _ (.inl (e.geometry.state fit47 (by decide))))
  have p48 : At a u48 192 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 24 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u48 22 + 24 = ptr (buffers a) ((a.input.layout.base.slot i) + 24) := by
    have eq : reg u48 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 24
  have grant : inside (buffers a).stateRegion (reg u48 22 + 24) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u48 9 = BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8) := by
    change s.mem.read64 (reg s 19 + 2184) = _
    rw [k.conn,addr]; exact read
  let u49 := opf9000ec9 u48
  have r48 := site48 e p48 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u49) (w := reg u48 9) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : readLE (original a) a.input.layout.base.root 8 < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u49) fitW bound mem
  have p49 : At a u49 196 := by
    refine ⟨?_,c.live,f⟩
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have path := (r47.append r48)
  have storeAddr : reg u48 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append,k.conn] at path
  exact ⟨u49,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p49.pc,k.conn,k.slot⟩⟩

end Quic.StreamNew.ARM64
