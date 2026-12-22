import Proofs.QuicMessageHashX86Rep
import Proofs.QuicRandomX86Moved
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

structure Sent (base : Val) (s t v : Cpu) (off n : Nat) : Prop where
  pc : v.rip = base+237
  live : v.ms = none
  df : v.flags.df = false
  sp : v.regs.rsp = s.regs.rsp-200
  node : v.regs.r15 = s.regs.r15
  count : v.regs.r12 = BitVec.ofNat 64 (n-min 32 n)
  dest : v.regs.rax = offset (cursor s off) (min 32 n)
  data : Emitted s t off n v.mem

def tailLog (base : Val) : List Event := [⟨base+237,3,[]⟩,⟨base+240,5,[]⟩]

theorem tailPath (e : Entry win base s) (span : Span s off n) (h : Sent base s t v off n) :
    ∃ u, Path base v (tailLog base) u ∧ Head base s (off+min 32 n) (n-min 32 n) u ∧
      Emitted s t off n u.mem := by
  have code := h.data.stable.code e
  have p := single237 code h.pc h.live
  have pc : (op237 v).rip = base+240 := by change v.rip+3 = _;rw [h.pc,BitVec.add_assoc];rfl
  have back : (op237 v).rip+5#64+(-222#64) = base+23 := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have q := single240 (s:=op237 v) code pc h.live (by rw [back];exact e.codeValid 23 (by decide))
  exact ⟨_,p.trans q,⟨back,h.live,h.df,h.sp,h.node,h.dest.trans (plus _ _ _),h.count,
    by have := span.extent;omega,h.data.stable⟩,h.data⟩

structure Moving (base : Val) (s u v : Cpu) (off n k : Nat) : Prop where
  pc : v.rip = base+232
  live : v.ms = none
  df : v.flags.df = false
  sp : v.regs.rsp = s.regs.rsp-200
  node : v.regs.r15 = s.regs.r15
  count : v.regs.r12 = BitVec.ofNat 64 (n-min 32 n)
  left : v.regs.rcx = BitVec.ofNat 64 (min 32 n-k)
  src : v.regs.rsi = offset (digestPtr s) k
  dest : v.regs.rdi = offset (cursor s off) k
  copied : Moved s off k u.mem v.mem

def byteEvent (base : Val) (s : Cpu) (off k : Nat) : Event :=
  ⟨base+232,2,[(.read,offset (digestPtr s) k,1),(.write,offset (cursor s off) k,1)]⟩

theorem repNext (e : Entry win base s) (span : Span s off n)
    (start : Selected base s t u off n 176) (h : Moving base s u v off n k) (fit : k < min 32 n) :
    ∃ w, Path base v [byteEvent base s off k] w ∧ Moving base s u w off n (k+1) := by
  have code := (h.copied.stable span (Nat.le_of_lt fit) start.data.stable).code e
  have nz : v.regs.rcx ≠ 0 := by
    rw [h.left]
    intro eq
    have l := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at l
    change min 32 n-k=0 at l
    omega
  have path := one (off:=232) code (by decide +kernel) h.pc h.live (dec232 win)
    (Quic.MessageHash.X86_64.repeatStep v h.live h.df nz)
  unfold observe at path
  simp only [h.pc,if_neg nz,h.src,h.dest] at path
  refine ⟨_,path,rfl,h.live,h.df,h.sp,h.node,h.count,?_,?_,?_,?_⟩
  · change v.regs.rcx-1 = _
    have eq : min 32 n-k = (min 32 n-(k+1))+1 := by omega
    rw [h.left,eq,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 1)
  · exact plus _ _ 1
  · exact plus _ _ 1
  · apply Quic.Copy.extend span.fit span.src (.inr span.apart) h.copied fit
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp [offset,Quic.Copy.address]
    · intro p apart
      exact Mem.read_write_ne _ _ _ _ (apart 0 (by decide))

theorem repPath (e : Entry win base s) (span : Span s off n)
    (start : Selected base s t u off n 176) (h : Moving base s u v off n 0) (fit : k ≤ min 32 n) :
    ∃ w, Path base v ((List.range k).map (byteEvent base s off)) w ∧ Moving base s u w off n k := by
  induction k with
  | zero => exact ⟨v,.done _,h⟩
  | succ k ih =>
    obtain ⟨mid,p,h'⟩ := ih (by omega)
    obtain ⟨w,q,last⟩ := repNext e span start h' fit
    rw [List.range_succ,List.map_append]
    exact ⟨w,p.trans q,last⟩

#print axioms repPath
end Quic.Random.X86_64
