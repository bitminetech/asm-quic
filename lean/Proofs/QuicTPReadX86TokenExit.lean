import Proofs.QuicTPReadX86TokenContinue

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

structure CopyArrived (a : Invocation os) (t : Cpu)
    (cur last : Address) (wire : Wire) (q : Pending) : Prop where
  frame : Framed a t
  live : t.ms = none
  pc : t.rip = a.b.child .copy
  returning : t.mem.readSize .q t.regs.rsp = copyResume a.b
  sp : t.regs.rsp = a.b.stackBase os.profile
  conn : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = cur
  stop : t.regs.r13 = a.b.stop
  stage : t.regs.rbp = a.b.stage os.profile
  df : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes t.mem) cur wire q
    ((0,mask (2::q.seen)) :: saved a.initial)
  dst : t.regs.rdi = tokenBase os.profile a.b
  src : t.regs.rsi = cur
  arg : t.regs.rdx = cell os.profile a.b 80
  count : wordAt (bytes t.mem) (cell os.profile a.b 80) = 16
  out : wordAt (bytes t.mem) (cell os.profile a.b 88) = tokenBase os.profile a.b + 16
  finish : wordAt (bytes t.mem) (cell os.profile a.b 24) = last

def copyInvokeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 tokenOffset,5,[(.write,b.stackBase p,8)]⟩]

open Quic.StreamFree.Registered (written wordWritten wordPreserved)

theorem arriveCopy (e : Loaded l a) (c : Children Cpu)
    (args : CopyArgs a s cur last wire q) (dest : canonical (a.b.child .copy) = true) :
    ∃ t, Route engine os.profile a.b c ((copyInvokeLog os.profile a.b).map Observation.step) s t ∧
      CopyArrived a t cur last wire q := by
  have h := args.mark
  let u := callToken s
  have g := e.geometry
  have stack : s.regs.rsp - 8 = a.b.stackBase os.profile := by
    rw [h.sp,Buffers.fp,Buffers.stackBase,BitVec.sub_sub]
    cases os <;> rfl
  have ret : s.rip + 5 = copyResume a.b := by
    rw [h.pc,copyResume,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have call := copyStep e h.frame h.live h.pc dest
  rw [stack,h.pc] at call
  have ok := (returnArea (a := a) g).1
  have scope : Scoped os.profile a.b (copyInvokeLog os.profile a.b) :=
    .cons (g.observed (d := tokenOffset) (by rw [size os];decide)
      (by decide) (singleAccess (x := (.write,a.b.stackBase os.profile,8))
        (show writes os.profile a.b (a.b.stackBase os.profile) 8 from .inr ok))) .empty
  obtain ⟨f,mem⟩ := store_at (t := u) (w := copyResume a.b) e h.frame (.inr ok)
    (by rw [← stack,← ret];rfl)
  have returned : u.mem.readSize .q u.regs.rsp = copyResume a.b := by
    change u.mem.readSize .q (s.regs.rsp-8) = _
    rw [stack,read_word _ _ (subvalid g.scratch ok)]
    change wordAt (bytes u.mem) (a.b.stackBase os.profile) = _
    rw [mem,wordWritten]
  have low := (returnArea (a := a) g).2
  have sz : os.profile.stack = 8 := by cases os <;> decide
  have away (x : Address) (ok : ¬ (Region.mk (a.b.stackBase os.profile) 8).Contains x) :
      bytes u.mem x.toNat = bytes s.mem x.toNat := by
    rw [mem]
    unfold Region.Contains at ok
    simp only [written,Quic.HeapAlloc.Write.apply,ok,if_false]
  have change : ScratchChange os.profile a.b (bytes s.mem) (bytes u.mem) := by
    intro v hv
    apply away
    exact fun hit => hv (.inr (by rw [sz];exact hit))
  have keep (d : Nat) (fit : d+8 ≤ frame os.profile) :
      wordAt (bytes u.mem) (cell os.profile a.b d) = wordAt (bytes s.mem) (cell os.profile a.b d) := by
    have pos := g.cellPos fit
    have top := g.child_nat
    have below : frame os.profile + os.profile.stack ≤ a.b.sp.toNat := g.below
    have fp := g.fp_nat
    rw [mem,wordPreserved _ _ _ _ (.inl (by omega))]
  refine ⟨u,.block call scope,f,h.live,?_,returned,stack,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,
    h.mem.transfer g (savedProtected {q with seen := 2 :: q.seen} a) change,args.dst,args.src,args.arg,
    (keep 80 (by cases os <;> decide)).trans args.count,
    (keep 88 (by cases os <;> decide)).trans args.out,
    (keep 24 (by cases os <;> decide)).trans args.finish⟩
  · change s.rip + 5 + tokenDistance = _
    rw [h.pc];exact copyTarget e

end Quic.TPRead.X86_64
