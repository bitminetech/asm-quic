import Proofs.QuicInitialDeriveX86Reload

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


theorem saltKept (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (hi : i < 1936) (sep : i+n ≤ 1568 ∨ 1616 ≤ i)
    (h : Staged (m.readSize .q) m.read (spot s 1568) salt) :
    Staged (l.readSize .q) l.read (spot s 1568) salt := by
  apply h.keep
  · intro j hj
    unfold spot
    rw [plus]
    exact wordKept e d hi (by omega) (by omega)
  · intro j hj
    change j < 20 at hj
    unfold spot
    rw [plus]
    exact d.kept e.stack hi (by omega) (by omega)

def cidHeaderLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+141,5,[(.write,spot s 1536+96,8)]⟩,⟨base+146,9,[(.write,spot s 1536+80,8)]⟩,
   ⟨base+155,9,[(.write,spot s 1536+88,8)]⟩]

theorem cidHeader (e : Entry os base s) (h : At base s t 141)
    (saltAt : Staged (t.mem.readSize .q) t.mem.read (spot s 1568) salt) :
    ∃ u, Path base t (cidHeaderLog base s) u ∧ At base s u 164 ∧
      Staged (u.mem.readSize .q) u.mem.read (spot s 1568) salt ∧
      Header (u.mem.readSize .q) (spot s 1616) (count s) := by
  let z141 := t
  have pc141 : z141.rip = base+141 := h.pc
  have sp := h.sp
  have f17 := h.fixed
  have p141 := single141 (s:=z141) (f17.code e) pc141 h.live
  have sp141 : z141.regs.rsp = spot s 1536 := sp
  rw [sp141] at p141
  let z146 := op141 z141
  have pc146 : z146.rip = base+146 := by
    change z141.rip+5 = _
    rw [pc141,BitVec.add_assoc];rfl
  have a141 : z141.regs.rsp+96 = spot s 1632 := by
    rw [sp141];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem146 : z146.mem = t.mem.writeSize .q (spot s 1632) (t.regs.r12) := by
    rw [← a141];rfl
  have d146 : Delta (bottom s) 1632 8 t.mem.read z146.mem.read := by
    rw [mem146];exact stored _ _ e _ (by decide)
  have f146 : Fixed s z146.mem := f17.next e d146 (by decide)
  have p146 := single146 (s:=z146) (f146.code e) pc146 h.live
  have sp146 : z146.regs.rsp = spot s 1536 := sp
  rw [sp146] at p146
  let z155 := op146 z146
  have pc155 : z155.rip = base+155 := by
    change z146.rip+9 = _
    rw [pc146,BitVec.add_assoc];rfl
  have a146 : z146.regs.rsp+80 = spot s 1616 := by
    rw [sp146];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem155 : z155.mem = z146.mem.writeSize .q (spot s 1616) (48) := by
    rw [← a146];rfl
  have d155 : Delta (bottom s) 1616 8 z146.mem.read z155.mem.read := by
    rw [mem155];exact stored _ _ e _ (by decide)
  have f155 : Fixed s z155.mem := f146.next e d155 (by decide)
  have p155 := single155 (s:=z155) (f155.code e) pc155 h.live
  have sp155 : z155.regs.rsp = spot s 1536 := sp
  rw [sp155] at p155
  let z164 := op155 z155
  have pc164 : z164.rip = base+164 := by
    change z155.rip+9 = _
    rw [pc155,BitVec.add_assoc];rfl
  have a155 : z155.regs.rsp+88 = spot s 1624 := by
    rw [sp155];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem164 : z164.mem = z155.mem.writeSize .q (spot s 1624) (24) := by
    rw [← a155];rfl
  have d164 : Delta (bottom s) 1624 8 z155.mem.read z164.mem.read := by
    rw [mem164];exact stored _ _ e _ (by decide)
  have f164 : Fixed s z164.mem := f155.next e d164 (by decide)
  refine ⟨z164,p141.trans (p146.trans p155),⟨pc164,h.live,h.df,sp,h.size,h.dst,h.cid,f164⟩,?_,?_,?_,?_⟩
  · exact saltKept e d164 (by decide) (by decide) (saltKept e d155 (by decide) (by decide)
      (saltKept e d146 (by decide) (by decide) saltAt))
  · rw [wordKept e d164 (by decide) (by decide) (by decide),mem155,read_write_word]
  · rw [show atByte (spot s 1616) 8 = spot s 1624 from plus _ _ _,mem164,read_write_word]
  · rw [show atByte (spot s 1616) 16 = spot s 1632 from plus _ _ _]
    rw [wordKept e d164 (by decide) (by decide) (by decide)]
    rw [wordKept e d155 (by decide) (by decide) (by decide),mem146,read_write_word,h.size,count,BitVec.ofNat_toNat]
    simp

end Quic.InitialDerive.X86_64
