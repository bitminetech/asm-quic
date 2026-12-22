import Expected.QuicDeriveKeysX86Outcome
import Proofs.QuicDeriveKeysX86Restore
import Proofs.QuicDeriveKeysMemory
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 800000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Part} {done : List UInt8}

def resume (base : Val) : Part → Val
  | .key => base+55
  | .iv => base+90
  | .hp => base+132

structure Resident (base : Val) (s t : Cpu) (done : List UInt8) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  stack : saved s t
  progress : Progress (bottom s) 1536 (pointers base s) s.mem.read t.mem.read done

structure Held (s t : Cpu) : Prop where
  src : t.regs.rbx = s.regs.rdi
  dst : t.regs.rbp = s.regs.rsi

structure Ready (base : Val) (s t : Cpu) (k : Part) (done : List UInt8) : Prop
    extends Resident base s t done, Held s t where
  pc : t.rip = expandPC base
  sp : t.regs.rsp = spillAddress s 12
  ret : Quic.ExpandLabel.X86_64.returnPC t = resume base k
  params : Quic.ExpandLabel.X86_64.pointers t = args (pointers base s) k

structure Returned (base : Val) (s t : Cpu) (k : Part) (done : List UInt8) : Prop
    extends Resident base s t done, Held s t where
  pc : t.rip = resume base k
  sp : t.regs.rsp = s.regs.rsp-88
  result : t.regs.rax = atByte (atByte s.regs.rsi k.start) k.length

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.regs.rsp.toNat-1528 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1528 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem off (e : Entry base s) : stackFree s a ↔ ¬within (bottom s) 1536 a := by
  unfold stackFree outside within
  rw [bottomNat e]
  omega

theorem Resident.cell (r : Resident base s t done) (e : Entry base s) (len : done.length ≤ 48)
    (a : Val) (h : clear s a) : t.mem.read a = s.mem.read a :=
  r.progress.frame a ((off e).mp h.1) (subspan len h.2)

theorem Resident.image (r : Resident base s t done) (e : Entry base s) (len : done.length ≤ 48) :
    readsImage t.mem.read base x86Image :=
  imageKept e (fun a h g => r.cell e len a ⟨h,g⟩)

theorem start (e : Entry base s) : Resident base s (afterPush .currentUnix s 6) [] := by
  refine ⟨e.running,e.forward,⟨fun i hi => savedWord e 6 (by decide) hi,?_⟩,beginFrame ?_⟩
  · change (spills s 6).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
    apply read_word_unchanged
    intro i hi
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    have := e.stackUpper
    unfold outside
    rw [offset_nat _ _ (by omega)]
    omega
  · intro a free
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    unfold within at free
    rw [bottomNat e] at free
    unfold outside
    omega

theorem Resident.push (r : Resident base s t done) (e : Entry base s) (ret : Val) (len : done.length ≤ 48)
    (mem : u.mem = t.mem.writeSize .q (spillAddress s 12) ret)
    (live : u.ms = none) (df : u.flags.df = false) : Resident base s u done := by
  have same (a : Val) (far : ¬within (bottom s) 1536 a) : u.mem.read a = t.mem.read a := by
    rw [mem]
    apply writeAway e _ _ _ (by decide) (by decide)
    have := e.stackLower
    unfold within at far
    rw [bottomNat e] at far
    unfold outside
    omega
  refine ⟨live,df,⟨?_,?_⟩,⟨?_,fun a h g => (same a h).trans (r.progress.frame a h g)⟩⟩
  · intro i hi
    rw [mem,read_other_word e _ _ (by omega) (by decide) (by omega)]
    exact r.stack.1 i hi
  · have eq := read_other_word (i:=0) (k:=12) e t.mem ret (by decide) (by decide) (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    rw [mem]
    exact eq.trans r.stack.2
  · refine Eq.trans ?_ r.progress.committed
    apply Quic.ExpandLabel.collect_eq
    intro i hi
    exact same _ (e.inputs.output.away (by omega))

theorem Ready.low (r : Ready base s t k done) : Quic.ExpandLabel.X86_64.bottom t = bottom s := by
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp,spillAddress,BitVec.sub_sub];rfl

theorem Ready.addr (r : Ready base s t k done) :
    t.regs.r10 = atByte s.regs.rsi k.start := congrArg Quic.ExpandLabel.Args.dst r.params

theorem Ready.len (r : Ready base s t k done) : t.regs.r9.toNat = k.length := by
  have eq : t.regs.r9 = BitVec.ofNat 64 k.length := congrArg Quic.ExpandLabel.Args.length r.params
  rw [eq]
  cases k <;> decide

end Quic.DeriveKeys.X86_64
