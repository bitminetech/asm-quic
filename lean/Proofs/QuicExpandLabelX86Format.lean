import Proofs.QuicExpandLabelX86Text
import Proofs.QuicExpandLabelX86Secret

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

theorem maskedHigh (m : Mem) (a x : Val) {y : Val} (eq : x = y) :
    m.writeSize .b a (((((x &&& 4294967295#64) &&& 4294967295#64) >>> (8 : Nat)) &&& 4294967295#64) &&& 255#64) =
    m.writeSize .b a (y >>> 8) := by
  rw [eq]
  unfold Mem.writeSize
  simp only [Size.bytes,Mem.writeN]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  bounded_cases i <;> simp (config := { decide := true }) [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ushiftRight]

theorem maskedLow (m : Mem) (a x : Val) {y : Val} (eq : x = y) :
    m.writeSize .b a (x &&& 255#64) =
    m.writeSize .b a y := by
  rw [eq]
  unfold Mem.writeSize
  simp only [Size.bytes,Mem.writeN]
  congr 1
  all_goals bv_decide

theorem maskedLabel (m : Mem) (a x : Val) {y : Val} (eq : x = y) :
    m.writeSize .b a (((x+6) &&& 4294967295#64) &&& 255#64) =
    m.writeSize .b a (y+6) := by
  rw [eq]
  unfold Mem.writeSize
  simp only [Size.bytes,Mem.writeN]
  congr 1
  all_goals bv_decide

def labelLen (s : Cpu) := s.regs.rdx.toNat
def ctxLen (s : Cpu) := s.regs.r8.toNat
def total (s : Cpu) := 10 + labelLen s + ctxLen s

theorem Entry.labels (e : Entry os base s) : labelLen s ≤ 32 := e.buffers.labelLen
theorem Entry.contexts (e : Entry os base s) : ctxLen s ≤ 32 := e.buffers.contextLen

def formatLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+116,5,[(.read,spot s 864+8,8)]⟩,
   ⟨base+121,2,[]⟩,
   ⟨base+123,3,[]⟩,
   ⟨base+126,2,[(.write,spot s 976,1)]⟩,
   ⟨base+128,3,[(.write,spot s 976+1,1)]⟩,
   ⟨base+131,5,[]⟩,
   ⟨base+136,3,[(.write,spot s 976+2,1)]⟩,
   ⟨base+139,10,[]⟩,
   ⟨base+149,4,[(.write,spot s 976+3,8)]⟩,
   ⟨base+153,4,[]⟩,
   ⟨base+157,3,[]⟩,
   ⟨base+160,3,[]⟩]

theorem formatPath (e : Entry os base s) (key : KeyReady base s t) :
    ∃ u, Path base t (formatLog base s) u ∧
      Armed base s u s.regs.rsi (spot s 985) (labelLen s) 163 ∧
      Contents s u.mem ∧ u.regs.r13 = s.regs.rcx ∧ collect u.mem.read (spot s 976) 9 = tlsPrefix s := by
  have h := key.atSite
  let z116 := t
  have pc116 : z116.rip = base+116 := h.pc
  have f116 := h.fixed
  have len : t.mem.readSize .q (t.regs.rsp+8) = s.regs.r9 := by
    rw [h.sp,show spot s 864+8 = spot s 872 from plus (bottom s) 864 8]
    exact key.contents.fields.len
  have p116 := single116 (s:=z116) (f116.code e) pc116 h.live
  rw [h.sp] at p116
  let z121 := op116 z116
  have pc121 : z121.rip = base+121 := by
    change z116.rip+5 = _
    rw [pc116,BitVec.add_assoc];rfl
  have p121 := single121 (s:=z121) (f116.code e) pc121 h.live
  let z123 := op121 z121
  have pc123 : z123.rip = base+123 := by
    change z121.rip+2 = _
    rw [pc121,BitVec.add_assoc];rfl
  have p123 := single123 (s:=z123) (f116.code e) pc123 h.live
  let z126 := op123 z123
  have pc126 : z126.rip = base+126 := by
    change z123.rip+3 = _
    rw [pc123,BitVec.add_assoc];rfl
  have p126 := single126 (s:=z126) (f116.code e) pc126 h.live
  have addr126 : z126.regs.rax = spot s 976 := key.ptr
  rw [addr126] at p126
  let z128 := op126 z126
  have pc128 : z128.rip = base+128 := by
    change z126.rip+2 = _
    rw [pc126,BitVec.add_assoc];rfl
  have mem128 : z128.mem = z116.mem.writeSize .b (spot s 976) (s.regs.r9 >>> 8) := by
    unfold z128 op126
    dsimp only
    rw [addr126]
    exact maskedHigh _ _ _ len
  have d128 : Delta (bottom s) 976 1 z116.mem.read z128.mem.read := by
    rw [mem128];exact storedByte _ _ _ _
  have f128 : Fixed s z128.mem := f116.next e d128 (by decide)
  have p128 := single128 (s:=z128) (f128.code e) pc128 h.live
  have addr128 : z128.regs.rax = spot s 976 := key.ptr
  rw [addr128] at p128
  let z131 := op128 z128
  have pc131 : z131.rip = base+131 := by
    change z128.rip+3 = _
    rw [pc128,BitVec.add_assoc];rfl
  have mem131 : z131.mem = z128.mem.writeSize .b (spot s 977) s.regs.r9 := by
    unfold z131 op128
    dsimp only
    rw [addr128,show spot s 976+1 = spot s 977 from plus (bottom s) 976 1]
    exact maskedLow _ _ _ len
  have d131 : Delta (bottom s) 977 1 z128.mem.read z131.mem.read := by
    rw [mem131];exact storedByte _ _ _ _
  have f131 : Fixed s z131.mem := f128.next e d131 (by decide)
  have p131 := single131 (s:=z131) (f131.code e) pc131 h.live
  let z136 := op131 z131
  have pc136 : z136.rip = base+136 := by
    change z131.rip+5 = _
    rw [pc131,BitVec.add_assoc];rfl
  have p136 := single136 (s:=z136) (f131.code e) pc136 h.live
  have addr136 : z136.regs.rax = spot s 976 := key.ptr
  rw [addr136] at p136
  let z139 := op136 z136
  have pc139 : z139.rip = base+139 := by
    change z136.rip+3 = _
    rw [pc136,BitVec.add_assoc];rfl
  have mem139 : z139.mem = z131.mem.writeSize .b (spot s 978) (s.regs.rdx+6) := by
    unfold z139 op136
    dsimp only
    rw [addr136,show spot s 976+2 = spot s 978 from plus (bottom s) 976 2]
    exact maskedLabel _ _ _ key.size
  have d139 : Delta (bottom s) 978 1 z131.mem.read z139.mem.read := by
    rw [mem139];exact storedByte _ _ _ _
  have f139 : Fixed s z139.mem := f131.next e d139 (by decide)
  have p139 := single139 (s:=z139) (f139.code e) pc139 h.live
  let z149 := op139 z139
  have pc149 : z149.rip = base+149 := by
    change z139.rip+10 = _
    rw [pc139,BitVec.add_assoc];rfl
  have p149 := single149 (s:=z149) (f139.code e) pc149 h.live
  have addr149 : z149.regs.rax = spot s 976 := key.ptr
  rw [addr149] at p149
  let z153 := op149 z149
  have pc153 : z153.rip = base+153 := by
    change z149.rip+4 = _
    rw [pc149,BitVec.add_assoc];rfl
  have mem153 : z153.mem = z139.mem.writeSize .q (spot s 979) 0x203331736c74#64 := by
    unfold z153 op149
    dsimp only
    rw [addr149,show spot s 976+3 = spot s 979 from plus (bottom s) 976 3]
    rfl
  have d153 : Delta (bottom s) 979 8 z139.mem.read z153.mem.read := by
    rw [mem153];exact stored _ _ e _ (by decide)
  have f153 : Fixed s z153.mem := f139.next e d153 (by decide)
  have p153 := single153 (s:=z153) (f153.code e) pc153 h.live
  let z157 := op153 z153
  have pc157 : z157.rip = base+157 := by
    change z153.rip+4 = _
    rw [pc153,BitVec.add_assoc];rfl
  have p157 := single157 (s:=z157) (f153.code e) pc157 h.live
  let z160 := op157 z157
  have pc160 : z160.rip = base+160 := by
    change z157.rip+3 = _
    rw [pc157,BitVec.add_assoc];rfl
  have p160 := single160 (s:=z160) (f153.code e) pc160 h.live
  let z163 := op160 z160
  have pc163 : z163.rip = base+163 := by
    change z160.rip+3 = _
    rw [pc160,BitVec.add_assoc];rfl
  have same : Same s t.mem z153.mem 864 88 :=
    ((((sameDelta (s:=s) e d128 (by decide) (by decide) (by decide)).trans
      (sameDelta (s:=s) e d131 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d139 (by decide) (by decide) (by decide))).trans
      (sameDelta (s:=s) e d153 (by decide) (by decide) (by decide)))
  refine ⟨_,p116.trans (p121.trans (p123.trans (p126.trans (p128.trans (p131.trans (p136.trans (p139.trans (p149.trans (p153.trans (p157.trans (p160))))))))))),⟨⟨pc163,h.live,h.df,h.sp,f153⟩,?_,key.label,?_⟩,
    key.contents.keep e same,key.context,?_⟩
  · change t.regs.rax+9 = _
    rw [key.ptr];exact plus _ _ 9
  · unfold labelLen
    rw [BitVec.ofNat_toNat]
    exact key.size
  · change collect z153.mem.read _ _ = _
    rw [mem153,mem139,mem131,mem128]
    exact prefixBytes e t.mem

end Quic.ExpandLabel.X86_64
