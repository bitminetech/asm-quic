import Proofs.QuicRandomX86Rep
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

def repLog (base : Val) (s : Cpu) (off n : Nat) : List Event :=
  [⟨base+176,2,[]⟩,⟨base+229,3,[]⟩] ++
  ((List.range (min 32 n)).map (byteEvent base s off) ++
    [⟨base+232,2,[]⟩,⟨base+234,3,[]⟩])

theorem slowPath (e : Entry win base s) (span : Span s off n)
    (h : Selected base s t u off n 176) (branch : Cc.ne.eval u.flags = true) :
    ∃ w, Path base u (repLog base s off n) w ∧ Sent base s t w off n := by
  have code := h.data.stable.code e
  have pc : u.rip = base+176 := h.pc
  have jump : u.rip+2#64+51#64 = base+229 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p := single176Yes code pc h.live branch (by rw [jump];exact e.codeValid 229 (by decide))
  have q := single229 (s:=op176Yes u) code jump h.live
  let a := op229 (op176Yes u)
  have init : Moving base s u a off n 0 := by
    refine ⟨?_,h.live,h.df,h.sp,h.node,h.count,h.amount,?_,?_,Quic.Copy.copied_zero _ _ _⟩
    · change u.rip+2#64+51#64+3#64 = _
      rw [jump,BitVec.add_assoc];rfl
    · simpa only [offset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.src
    · simpa only [offset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.dest
  obtain ⟨b,r,g⟩ := repPath e span h init (Nat.le_refl _)
  have emitted := g.copied.emitted e span h.data h.hash
  have code' := emitted.stable.code e
  have zero : b.regs.rcx = 0 := by rw [g.left,Nat.sub_self];rfl
  have z := one (off:=232) code' (by decide +kernel) g.pc g.live (dec232 win)
    (Quic.MessageHash.X86_64.emptyStep b g.live zero)
  unfold observe at z
  simp only [g.pc,if_pos zero,BitVec.add_assoc] at z
  let c := {b with rip := base+234}
  have fin := single234 (s:=c) code' rfl g.live
  exact ⟨_,(p.trans q).trans (r.trans (z.trans fin)),
    by change base+234+3 = _;rw [BitVec.add_assoc];rfl,
    g.live,g.df,g.sp,g.node,g.count,g.dest,emitted⟩

#print axioms slowPath
end Quic.Random.X86_64
