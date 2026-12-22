import Proofs.QuicSendVNARM64Test
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

variable {src : Address} {n : Nat} {before : View}

def enterLog (base : Address) (i : Nat) : List Event :=
  [⟨offset base (4*i),4,[]⟩,⟨offset base (4*(i+1)),4,[]⟩]

def resumeLog (base sp : Address) (i : Nat) : List Event :=
  [⟨offset base (4*i),4,[(.read,sp+104,8)]⟩,⟨offset base (4*(i+1)),4,[]⟩]

theorem enter37 (e : Entry os base s) (h : At base s t 148 before)
    (dst : reg t 0 = offset (data s).slot k) (sr : reg t 1 = src)
    (slot : reg t 22 = (data s).slot)
    (amount : t.mem.read64 (stack s+96) = BitVec.ofNat 64 n) :
    ∃ u, Path base t (enterLog base 37) u ∧ CopyStart base s u before src k n 156 ∧
      reg u 24 = reg t 24 ∧ u.mem = t.mem := by
  have a := one (s:=t) (k:=37) (h.ready.stable.code e) (by decide) h.pc h.live dec37 (op37_eq _ _)
  have pc : (op37 t).pc = base+152 := by
    change t.pc+4 = _
    rw [h.pc,offset,BitVec.add_assoc];rfl
  have b := one (s:=op37 t) (k:=38) (h.ready.stable.code e) (by decide) pc h.live dec38 (op38_eq _ _)
  refine ⟨_,a.trans b,⟨?_,h.live,h.sp,h.header,h.size,slot,h.event,h.scratch,h.node,
    h.ready,dst,sr,congrArg (· + 96) h.sp,amount,?_⟩,rfl,rfl⟩
  · change (op37 t).pc+(-54840) = _
    rw [pc,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change (op37 t).pc+4 = _
    rw [pc,BitVec.add_assoc];rfl

theorem enter97 (e : Entry os base s) (h : At base s t 388 before)
    (dst : reg t 0 = offset (data s).slot k) (sr : reg t 1 = src)
    (slot : reg t 22 = (data s).slot)
    (amount : t.mem.read64 (stack s+96) = BitVec.ofNat 64 n) :
    ∃ u, Path base t (enterLog base 97) u ∧ CopyStart base s u before src k n 396 ∧
      reg u 24 = reg t 24 ∧ u.mem = t.mem := by
  have a := one (s:=t) (k:=97) (h.ready.stable.code e) (by decide) h.pc h.live dec97 (op37_eq _ _)
  have pc : (op37 t).pc = base+392 := by
    change t.pc+4 = _
    rw [h.pc,offset,BitVec.add_assoc];rfl
  have b := one (s:=op37 t) (k:=98) (h.ready.stable.code e) (by decide) pc h.live dec98 (op98_eq _ _)
  refine ⟨_,a.trans b,⟨?_,h.live,h.sp,h.header,h.size,slot,h.event,h.scratch,h.node,
    h.ready,dst,sr,congrArg (· + 96) h.sp,amount,?_⟩,rfl,rfl⟩
  · change (op37 t).pc+(-55080) = _
    rw [pc,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change (op37 t).pc+4 = _
    rw [pc,BitVec.add_assoc];rfl

theorem resume (e : Entry os base s) (h : At base s t (4*i) before)
    (site : i = 39 ∨ i = 99) :
    ∃ u, Path base t (resumeLog base (stack s) i) u ∧ At base s u (4*i+56) before ∧
      reg u 0 = t.mem.read64 (stack s+104) ∧ reg u 22 = reg t 22 ∧ reg u 24 = reg t 24 ∧ u.mem = t.mem := by
  have al := stackAlign e h.sp
  have rd : t.mem.canRead (t.sp+104) 8 = true := by
    rw [h.sp];exact h.ready.stable.stackRead e (i:=104) (by decide)
  have d : Arm64.decode words[i]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := by
    rcases site with rfl|rfl
    · exact dec39
    · exact dec99
  have a := one (s:=t) (k:=i) (h.ready.stable.code e) (by omega) h.pc h.live d (op39_eq _ _ al rd)
  have pc : (op39 t).pc = offset base (4*(i+1)) := by
    change t.pc+4 = _
    rw [h.pc,show 4*(i+1) = 4*i+4 by omega,← plus];rfl
  have d' : Arm64.decode words[i+1]! = some (.b 52) := by
    rcases site with rfl|rfl
    · exact dec40
    · exact dec100
  have b := one (s:=op39 t) (k:=i+1) (h.ready.stable.code e) (by omega) pc h.live d' (op40_eq _ _)
  have trace : Path base t (resumeLog base (stack s) i) (op40 (op39 t)) := by
    rw [← h.sp]
    rcases site with rfl|rfl <;> exact a.trans b
  refine ⟨_,trace,⟨?_,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,h.ready⟩,?_,rfl,rfl,rfl⟩
  · change (op39 t).pc+52 = _
    rw [pc,show 4*i+56 = 4*(i+1)+52 by omega,← plus];rfl
  · change t.mem.read64 (t.sp+104) = _
    rw [h.sp]

end Quic.SendVN.ARM64
