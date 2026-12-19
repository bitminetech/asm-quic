import Proofs.QuicTPReadX86CopyRun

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


theorem CopyArrived.back (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (z : CopyGrant a) (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16)
    (aligned : tokenMask os.profile a.b cur = 0) (fresh : 2 ∉ q.seen) :
    ∃ t, Route engine os.profile a.b (readerChildren a)
        [.nested .copy (.inr (.inr (copyTrace os.profile a.b cur)))] s t ∧
      LoopAt a t 1039 cur wire (tokenState q v) ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  obtain ⟨t,path,pc,live,sp,conn,cursor,stop,stage,ambient,mem⟩ := h.execute e z seg sz aligned
  have g := e.geometry
  have byteView (m : Mem) (x : Address) : m.read x = (bytes m x.toNat).toBitVec :=
    (congrArg UInt8.toBitVec (Quic.StreamAdvance.X86_64.bytes_address m x)).symm
  obtain ⟨change,value⟩ := copyEffect (t := bytes t.mem) g (h.mem.words.segment g seg) sz
    (byteView s.mem) (byteView t.mem) mem
  have f : Framed a t := by
    apply h.frame.extend
    intro x miss
    have outside : ¬ Quic.Copy.Inside (tokenBase os.profile a.b) 16 x :=
      fun hit => miss (.inr (Quic.StreamFree.Registered.submem g.tokenWritable hit))
    exact (mem x).trans (if_neg outside)
  have apart : TokenFree os.profile ((0,mask (2::q.seen))::saved a.initial) := by
    intro j hj
    have base : stageOffset os.profile = 96 := by cases os <;> rfl
    simp [saved] at hj;omega
  have endWord := change.kept g (d := 24) (g.frameWord (by cases os <;> decide) (by decide))
    (g.cellPos (by cases os <;> decide)) (by cases os <;> decide)
  have stack : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,Buffers.stackBase,Buffers.fp,writable,BitVec.ofNat_add,← BitVec.sub_sub,
      show os.profile.stack = 8 by cases os <;> decide]
    exact BitVec.sub_add_cancel _ _
  have other : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s :=
    congrArg (fun x => (x.1.df,x.2)) ambient
  exact ⟨t,path,⟨f,live,pc,stack,conn.trans h.conn,cursor.trans h.cursor,stop.trans h.stop,
    stage.trans h.stage,(congrArg Prod.fst other).trans h.df,other.trans h.ambient,
    h.mem.installToken g fresh apart change value⟩,endWord.trans h.finish⟩

end Quic.TPRead.X86_64
