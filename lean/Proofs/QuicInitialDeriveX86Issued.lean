import Expected.QuicInitialDeriveX86Outcome
import Proofs.QuicInitialDeriveX86Pair

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}

def keyAt (base : Val) (s t : Cpu) (side : Side) :=
  collect t.mem.read (spot s 1696) 32 = secret (input (pointers base s) (count s) s.mem.read) side

structure Issued (base : Val) (s t : Cpu) (ra : Nat) (done : List UInt8) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1528
  link : t.mem.readSize .q t.regs.rsp = atByte base ra
  dst : t.regs.rbp = s.regs.rdi
  stable : Stable s t.mem
  progress : Progress (bottom s) 1936 (pointers base s) s.mem.read t.mem.read done
  seed : Quic.ExpandLabel.collect t.mem.read (spot s 1664) 32 =
    InitialDerive.initial (input (pointers base s) (count s) s.mem.read)

structure ForExpand (base : Val) (s t : Cpu) (side : Side) (ra : Nat) (done : List UInt8) : Prop
    extends Issued base s t ra done where
  pc : t.rip = expandPC base
  args : Quic.ExpandLabel.X86_64.pointers t =
    InitialDerive.expand (pointers base s) (spot s 1664) (spot s 1696) side

structure ForDerive (base : Val) (s t : Cpu) (side : Side) (ra : Nat) (done : List UInt8) : Prop
    extends Issued base s t ra done where
  pc : t.rip = derivePC base
  args : Quic.DeriveKeys.X86_64.pointers (derivePC base) t =
    InitialDerive.derive (pointers base s) (spot s 1696) side
  key : keyAt base s t side

theorem Stable.same (h : Stable s m) (e : Entry os base s) (sep : free s a) : m.read a = s.mem.read a := by
  refine (h _ (.inl sep)).trans (prologueAway e 6 (by decide) ?_)
  have := sep.1
  unfold stackFree outside at this
  unfold outside
  omega

theorem Issued.available (h : Issued base s t ra done) (e : Entry os base s) : Available s t :=
  ⟨h.sp,fun _ sep => h.stable.same e sep⟩

theorem Phase.invoke (h : Phase base s t start done) (e : Entry os base s)
    (le : done.length ≤ 96) (eq : u.mem = t.mem) (live : u.ms = none)
    (df : u.flags.df = false) (dst : u.regs.rbp = s.regs.rdi) :
    Issued base s (X86_64.invoke s u target (atByte base ra)) ra done ∧
    (∀ d, keyAt base s t d → keyAt base s (X86_64.invoke s u target (atByte base ra)) d) := by
  have d : Delta (bottom s) 1528 8 t.mem.read
      (X86_64.invoke s u target (atByte base ra)).mem.read := by
    rw [invokeMem,eq]
    exact stored _ _ e _ (by decide)
  have body (k : Nat) (lo : 1664 ≤ k) (hi : k ≤ 1696) :
      collect (X86_64.invoke s u target (atByte base ra)).mem.read (spot s k) 32 =
        collect t.mem.read (spot s k) 32 :=
    collect_eq (fun i fit => d.payload e.stack (by decide) (by omega) (by omega) i fit)
  refine ⟨⟨live,df,rfl,read_write_word _ _ _,dst,?_,
    h.progress.keep e.buffers le (fun _ hit => d.outside e.stack (by decide) (by decide) hit),
    (body 1664 (by decide) (by decide)).trans h.seed⟩,fun _ k => (body 1696 (by decide) (by decide)).trans k⟩
  intro a ha
  refine Eq.trans (d a ?_) (h.stable a ha)
  rw [within,e.stack.index (by decide),e.low]
  have := e.stackLower
  rcases ha with free|spill
  · have := free.1
    unfold stackFree outside at this
    omega
  · omega

end Quic.InitialDerive.X86_64
