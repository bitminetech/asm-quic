import Proofs.QuicTPReadX86OutputRun

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



open Quic.HeapAlloc (readLE)
private theorem unpack (m : Bytes) (ptr : Address) (v : Nat) (small : v < 2^64)
    (eq : wordAt m ptr = BitVec.ofNat 64 v) : readLE m ptr.toNat 8 = v := by
  have bd : readLE m ptr.toNat 8 < 2^64 := Quic.StreamDropRx.readLE_bound _ _ _
  simpa only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd,Nat.mod_eq_of_lt small] using congrArg BitVec.toNat eq

theorem copiedLimits (e : Loaded l a) (h : LoopAt a s 1365 a.b.stop [] q)
    (copy : CopiedPrefix os.profile a.b (bytes s.mem) (bytes t.mem) 96 2040 72) :
    Publishing os.profile a.b (bytes a.initial.mem) (bytes s.mem) (bytes t.mem) q
      ((0,mask q.seen)::saved a.initial) 9 := by
  have g := e.geometry
  refine ⟨h.mem,copy.kept,?_⟩
  intro i hi
  split
  · rename_i hit
    let j := (i-2040)/8
    have hj : j < 9 := by unfold j;omega
    have stage : stageOffset os.profile = 96 := by cases os <;> rfl
    have fit : 96+8*j+8 ≤ frame os.profile := by
      rw [show frame os.profile = 248 by cases os <;> rfl];omega
    let ptr := cell os.profile a.b (96+8*j)
    let old := view (bytes a.initial.mem) a.b.connection
    obtain ⟨small,_,entry⟩ := limitFacts old h.mem.tracked.staged 0 hj
    have eq := (Publishing.start h.mem g).load g hj
    rw [stage] at eq
    have read : readLE (bytes s.mem) ptr.toNat 8 = readLE (publish old q) (2040+8*j) 8 := by
      rw [readback_word _ _ _ _ (by omega) small entry]
      exact unpack (bytes s.mem) ptr _ small eq
    have lo : 2040+8*j ≤ i := by unfold j;omega
    have byte := Quic.OnOpenStream.sameBytes read (i-(2040+8*j)) (by unfold j;omega)
    rw [Nat.add_sub_of_le lo] at byte
    have cp := copy.copied (i-2040) (by omega)
    rw [Nat.add_sub_of_le hit.1,g.cellPos (by cases os <;> decide)] at cp
    refine cp.trans (Eq.trans ?_ byte)
    unfold ptr
    rw [g.cellPos fit]
    exact congrArg (bytes s.mem) (by omega)
  · exact (copy.same i (by omega)).trans (h.mem.record g i hi)

def limitSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+1365,3,[]⟩,
   ⟨b.entry+1368,7,[]⟩,
   ⟨b.entry+1375,5,[]⟩]

theorem limitSetupScope (e : Loaded l a) : Scoped os.profile a.b (limitSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1365)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1375)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def publishLog (p : Profile) (b : Buffers) :=
  limitSetupLog b ++ transferLog p b 1380 96 2040 72

theorem publishLimits (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1365 a.b.stop [] q) :
    ∃ t, Route engine os.profile a.b c ((publishLog os.profile a.b).map Observation.step) s t ∧
      CommitAt a t 1382 ∧ t.regs.rsi = cell os.profile a.b 168 ∧
      Publishing os.profile a.b (bytes a.initial.mem) (bytes s.mem) (bytes t.mem) q
        ((0,mask q.seen)::saved a.initial) 9 := by
  let u := outputOp0 s
  let w := outputOp1 u
  let y := outputOp2 w
  have p1 : u.rip = a.b.entry + 1368 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : w.rip = a.b.entry + 1375 := by
    change u.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : y.rip = a.b.entry + 1380 := by
    change w.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := outputOpStep0 e h.frame h.live h.pc
  have r1 := outputOpStep1 (s := u) e (h.frame.sameMem rfl) h.live p1
  have r2 := outputOpStep2 (s := w) e (h.frame.sameMem rfl) h.live p2
  have path : Path engine os.profile a.b (limitSetupLog a.b) s y := by
    simpa [observe,h.pc,p1,p2,limitSetupLog] using (r0.append r1).append r2
  have hh : CommitAt a y 1380 := ⟨h.frame.sameMem rfl,h.live,p3,h.sp,h.conn,h.df,h.ambient,
    h.mem.words.saved.tail⟩
  have plan : Transfer os.profile a.b 1380 96 2040 72 :=
    ⟨.inl rfl,by cases os <;> decide,by decide⟩
  have src : y.regs.rsi = cell os.profile a.b 96 := by
    change s.regs.rbp = _
    rw [h.stage,Buffers.stage,show stageOffset os.profile = 96 by cases os <;> rfl];rfl
  obtain ⟨t,run,ht,cp,next⟩ := transfer e c plan hh src (congrArg (· + 2040) h.conn) rfl
  refine ⟨t,?_,ht,?_,copiedLimits e h cp⟩
  · rw [publishLog,List.map_append];exact (Route.block path (limitSetupScope e)).append run
  · rw [next,relativeAddress,cell,BitVec.add_assoc];rfl

end Quic.TPRead.X86_64
