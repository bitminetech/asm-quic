import Proofs.QuicTPReadX86CIDArgs
import Proofs.QuicTPReadCIDSpill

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

variable {k : Identity}

structure CIDArrived (a : Invocation os) (t : Cpu) (k : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  frame : Framed a t
  live : t.ms = none
  pc : t.rip = a.b.child .cid
  returning : t.mem.readSize .q t.regs.rsp = cidResume k a.b
  sp : t.regs.rsp = a.b.stackBase os.profile
  conn : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = cur
  stop : t.regs.r13 = a.b.stop
  stage : t.regs.rbp = a.b.stage os.profile
  df : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes t.mem) cur wire q
    ((0,mask q.seen) :: saved a.initial)
  ptr : t.regs.rdi = (a.b.slot os.profile)
  sizePtr : t.regs.rsi = (cell os.profile a.b (countOffset os.profile))
  record : t.regs.rdx = (Quic.Equal.address a.b.connection k.offset)
  output : t.regs.rcx = (cell os.profile a.b (resultOffset os.profile))
  finish : wordAt (bytes t.mem) (cell os.profile a.b 24) = last
  count : wordAt (bytes t.mem) (cell os.profile a.b (countOffset os.profile)) = BitVec.ofNat 64 v.length
  data : Stores t.mem.read (a.b.slot os.profile) v

def cidInvokeLog (k : Identity) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (cidOffset k),5,[(.write,b.stackBase p,8)]⟩]

open Quic.StreamFree.Registered (written wordWritten wordPreserved)

theorem arriveCID (e : Loaded l a) (c : Children Cpu)
    (args : CIDArgs a s k cur last wire v q) (dest : canonical (a.b.child .cid) = true) (small : v.length ≤ 20) :
    ∃ t, Route engine os.profile a.b c ((cidInvokeLog k os.profile a.b).map Observation.step) s t ∧
      CIDArrived a t k cur last wire v q := by
  have h := args.loop
  let u := callCID k s
  have g := e.geometry
  have stack : s.regs.rsp - 8 = a.b.stackBase os.profile := by
    rw [h.sp,Buffers.fp,Buffers.stackBase,BitVec.sub_sub]
    cases os <;> rfl
  have ret : s.rip + 5 = cidResume k a.b := by
    rw [h.pc,cidResume,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have call := cidStep k e h.frame h.live h.pc dest
  rw [stack,h.pc] at call
  have ok := (returnArea (a := a) g).1
  have scope : Scoped os.profile a.b (cidInvokeLog k os.profile a.b) :=
    .cons (g.observed (d := cidOffset k) (by rw [size os];cases k <;> decide)
      (by decide) (singleAccess (x := (.write,a.b.stackBase os.profile,8))
        (show writes os.profile a.b (a.b.stackBase os.profile) 8 from .inr ok))) .empty
  obtain ⟨f,mem⟩ := store_at (t := u) (w := cidResume k a.b) e h.frame (.inr ok)
    (by rw [← stack,← ret];rfl)
  have returned : u.mem.readSize .q u.regs.rsp = cidResume k a.b := by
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
    h.mem.transfer g (savedProtected q a) change,args.ptr,args.sizePtr,args.record,args.output,
    (keep 24 (by cases os <;> decide)).trans args.finish,
    (keep (countOffset os.profile) (by cases os <;> decide)).trans args.count,?_⟩
  · change s.rip + 5 + cidDistance k = _
    rw [h.pc,cidTarget e]
  · intro i hi
    rw [← args.data i hi]
    have addr := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).2
    let x := relativeAddress (a.b.slot os.profile) i
    have eq := away x (by unfold Region.Contains;dsimp only [x];omega)
    change Quic.StreamAdvance.X86_64.bytes u.mem x.toNat = Quic.StreamAdvance.X86_64.bytes s.mem x.toNat at eq
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq

end Quic.TPRead.X86_64
