import Proofs.QuicHkdfExtractX86If
import Expected.QuicHkdfExtractX86Outer

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

theorem Outer.trans {xs ys} (h : Outer base s xs t) (g : Outer base t ys u) :
    Outer base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | cons front _ ih => exact .cons front (ih g)

structure Ready (base : Val) (s t u : Cpu) (src : Val) (k other stop : Nat) : Prop where
  atSite : At base s u stop
  headers : Headers s u.mem
  payload : Filled s.mem.read u.mem.read src (spot s k)
  preserved : ∀ i < 32, u.mem.read (atByte (spot s other) i) = t.mem.read (atByte (spot s other) i)

def wordsLog168 (base : Val) (s : Cpu) (src : Val) : List Segment :=
  [.body [⟨base+168,8,[(.write,spot s 848+304,8)]⟩,
   ⟨base+176,4,[]⟩,
   ⟨base+180,8,[(.write,spot s 848+312,8)]⟩,
   ⟨base+188,8,[]⟩,⟨base+196,5,[(.write,spot s 848-8,8)]⟩],
   .copy (copyLog base s src 904),
   .body [⟨base+201,8,[(.read,spot s 848+304,8)]⟩,
   ⟨base+209,8,[(.read,spot s 848+312,8)]⟩,⟨base+217,2,[]⟩]]

theorem words168 (e : Entry os base s) (arm : Armed base s t src 904 168)
    (hd : Headers s t.mem) (g : Source (bottom s) 1232 src) (ne : src ≠ 0)
    (al : src.toNat%8 = 0) :
    ∃ u, Outer base t (wordsLog168 base s src) u ∧ Ready base s t u src 904 960 227 := by
  have h := arm.atSite
  let z168 := t
  have pc168 : z168.rip = base+168 := h.pc
  have sp := h.sp
  have f168 := h.fixed
  have p168 := single168 (s:=z168) (f168.code e) pc168 h.live
  have sp168 : z168.regs.rsp = spot s 848 := sp
  rw [sp168] at p168
  let z176 := op168 z168
  have pc176 : z176.rip = base+176 := by
    change z168.rip+8 = _
    rw [pc168,BitVec.add_assoc];rfl
  have a168 : z168.regs.rsp+304 = spot s 1152 := by
    rw [sp168];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem176 : z176.mem = z168.mem.writeSize .q (spot s 1152) (t.regs.rdx) := by
    rw [← a168];rfl
  have d176 : Delta (bottom s) 1152 8 z168.mem.read z176.mem.read := by
    rw [mem176];exact stored _ _ e _ (by decide)
  have f176 : Fixed s z176.mem := f168.next e d176 (by decide)
  have p176 := single176 (s:=z176) (f176.code e) pc176 h.live
  let z180 := op176 z176
  have pc180 : z180.rip = base+180 := by
    change z176.rip+4 = _
    rw [pc176,BitVec.add_assoc];rfl
  have p180 := single180 (s:=z180) (f176.code e) pc180 h.live
  have sp180 : z180.regs.rsp = spot s 848 := sp
  rw [sp180] at p180
  let z188 := op180 z180
  have pc188 : z188.rip = base+188 := by
    change z180.rip+8 = _
    rw [pc180,BitVec.add_assoc];rfl
  have a180 : z180.regs.rsp+312 = spot s 1160 := by
    rw [sp180];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem188 : z188.mem = z176.mem.writeSize .q (spot s 1160) (t.regs.rdi+t.regs.rdx) := by
    rw [← a180];rfl
  have d188 : Delta (bottom s) 1160 8 z176.mem.read z188.mem.read := by
    rw [mem188];exact stored _ _ e _ (by decide)
  have f188 : Fixed s z188.mem := f176.next e d188 (by decide)
  have p188 := single188 (s:=z188) (f188.code e) pc188 h.live
  let z196 := op188 z188
  have pc196 : z196.rip = base+196 := by
    change z188.rip+8 = _
    rw [pc188,BitVec.add_assoc];rfl
  let v := invoke s z196 (copyPC base) (base+201)
  have jump := call196 (t:=z196) e f188 pc196 h.live h.sp
  have slot : v.mem = z188.mem.writeSize .q (spot s 840) (base+201) := rfl
  have ds : Delta (bottom s) 840 8 z188.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v 904 201 := by
    refine ⟨h.live,h.df,rfl,h.salt,h.ikm,h.dst,f188.next e ds (by decide),arm.dest,?_,
      read_write_word _ _ _,by decide,by decide,by decide,by decide⟩
    rw [wordKept e ds (by decide) (by decide) (by decide),
      wordKept e d188 (by decide) (by decide) (by decide),mem176,read_write_word]
    exact arm.amount
  have arg : v.regs.rdx = spot s 1152 := by
    change t.regs.rsp+304 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨mid,run,a,delta,data⟩ := copyLeaf e leaf rfl arg arm.source g ne al
  have h1 := hd.keep e d176 (by decide) (by decide) (by decide)
  have h2 := h1.keep e d188 (by decide) (by decide) (by decide)
  have h3 := h2.keep e ds (by decide) (by decide) (by decide)
  have h4 := h3.keep e delta (by decide) (by decide) (by decide)
  let z201 := mid
  have pc201 : z201.rip = base+201 := a.pc
  have f201 := a.fixed
  have sp := a.sp
  have h := a
  have p201 := single201 (s:=z201) (f201.code e) pc201 h.live
  have sp201 : z201.regs.rsp = spot s 848 := sp
  rw [sp201] at p201
  let z209 := op201 z201
  have pc209 : z209.rip = base+209 := by
    change z201.rip+8 = _
    rw [pc201,BitVec.add_assoc];rfl
  have p209 := single209 (s:=z209) (f201.code e) pc209 h.live
  have sp209 : z209.regs.rsp = spot s 848 := sp
  rw [sp209] at p209
  let z217 := op209 z209
  have pc217 : z217.rip = base+217 := by
    change z209.rip+8 = _
    rw [pc209,BitVec.add_assoc];rfl
  have target : z217.rip+2#64+8#64 = base+227 := by rw [pc217,BitVec.add_assoc,BitVec.add_assoc];rfl
  have skip := single217 (s:=z217) (a.fixed.code e) pc217 a.live
    (by rw [target];exact e.codeValid 227 (by decide))
  refine ⟨_,.cons (.body ((p168.trans (p176.trans (p180.trans (p188)))).trans jump))
    (.cons (.copy run) (.cons (.body ((p201.trans (p209)).trans skip)) (.done _))),
    ⟨target,a.live,a.df,a.sp,a.salt,a.ikm,a.dst,a.fixed⟩,h4,data,?_⟩
  intro i hi
  change mid.mem.read _ = _
  rw [delta.payload (k:=960) e.area.stack (by decide) (by decide) (by decide) i hi,
    ds.payload (k:=960) e.area.stack (by decide) (by decide) (by decide) i hi,
    d188.payload (k:=960) e.area.stack (by decide) (by decide) (by decide) i hi,
    d176.payload (k:=960) e.area.stack (by decide) (by decide) (by decide) i hi]

def wordsLog256 (base : Val) (s : Cpu) (src : Val) : List Segment :=
  [.body [⟨base+256,8,[(.write,spot s 848+304,8)]⟩,
   ⟨base+264,4,[]⟩,
   ⟨base+268,8,[(.write,spot s 848+312,8)]⟩,
   ⟨base+276,8,[]⟩,⟨base+284,5,[(.write,spot s 848-8,8)]⟩],
   .copy (copyLog base s src 960),
   .body [⟨base+289,8,[(.read,spot s 848+304,8)]⟩,
   ⟨base+297,8,[(.read,spot s 848+312,8)]⟩,⟨base+305,2,[]⟩]]

theorem words256 (e : Entry os base s) (arm : Armed base s t src 960 256)
    (hd : Headers s t.mem) (g : Source (bottom s) 1232 src) (ne : src ≠ 0)
    (al : src.toNat%8 = 0) :
    ∃ u, Outer base t (wordsLog256 base s src) u ∧ Ready base s t u src 960 904 315 := by
  have h := arm.atSite
  let z256 := t
  have pc256 : z256.rip = base+256 := h.pc
  have sp := h.sp
  have f256 := h.fixed
  have p256 := single256 (s:=z256) (f256.code e) pc256 h.live
  have sp256 : z256.regs.rsp = spot s 848 := sp
  rw [sp256] at p256
  let z264 := op256 z256
  have pc264 : z264.rip = base+264 := by
    change z256.rip+8 = _
    rw [pc256,BitVec.add_assoc];rfl
  have a256 : z256.regs.rsp+304 = spot s 1152 := by
    rw [sp256];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem264 : z264.mem = z256.mem.writeSize .q (spot s 1152) (t.regs.rdx) := by
    rw [← a256];rfl
  have d264 : Delta (bottom s) 1152 8 z256.mem.read z264.mem.read := by
    rw [mem264];exact stored _ _ e _ (by decide)
  have f264 : Fixed s z264.mem := f256.next e d264 (by decide)
  have p264 := single264 (s:=z264) (f264.code e) pc264 h.live
  let z268 := op264 z264
  have pc268 : z268.rip = base+268 := by
    change z264.rip+4 = _
    rw [pc264,BitVec.add_assoc];rfl
  have p268 := single268 (s:=z268) (f264.code e) pc268 h.live
  have sp268 : z268.regs.rsp = spot s 848 := sp
  rw [sp268] at p268
  let z276 := op268 z268
  have pc276 : z276.rip = base+276 := by
    change z268.rip+8 = _
    rw [pc268,BitVec.add_assoc];rfl
  have a268 : z268.regs.rsp+312 = spot s 1160 := by
    rw [sp268];unfold spot atByte;rw [BitVec.add_assoc];rfl
  have mem276 : z276.mem = z264.mem.writeSize .q (spot s 1160) (t.regs.rdi+t.regs.rdx) := by
    rw [← a268];rfl
  have d276 : Delta (bottom s) 1160 8 z264.mem.read z276.mem.read := by
    rw [mem276];exact stored _ _ e _ (by decide)
  have f276 : Fixed s z276.mem := f264.next e d276 (by decide)
  have p276 := single276 (s:=z276) (f276.code e) pc276 h.live
  let z284 := op276 z276
  have pc284 : z284.rip = base+284 := by
    change z276.rip+8 = _
    rw [pc276,BitVec.add_assoc];rfl
  let v := invoke s z284 (copyPC base) (base+289)
  have jump := call284 (t:=z284) e f276 pc284 h.live h.sp
  have slot : v.mem = z276.mem.writeSize .q (spot s 840) (base+289) := rfl
  have ds : Delta (bottom s) 840 8 z276.mem.read v.mem.read := by
    rw [slot];exact stored _ _ e _ (by decide)
  have leaf : Leaf base s v 960 289 := by
    refine ⟨h.live,h.df,rfl,h.salt,h.ikm,h.dst,f276.next e ds (by decide),arm.dest,?_,
      read_write_word _ _ _,by decide,by decide,by decide,by decide⟩
    rw [wordKept e ds (by decide) (by decide) (by decide),
      wordKept e d276 (by decide) (by decide) (by decide),mem264,read_write_word]
    exact arm.amount
  have arg : v.regs.rdx = spot s 1152 := by
    change t.regs.rsp+304 = _
    rw [sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  obtain ⟨mid,run,a,delta,data⟩ := copyLeaf e leaf rfl arg arm.source g ne al
  have h1 := hd.keep e d264 (by decide) (by decide) (by decide)
  have h2 := h1.keep e d276 (by decide) (by decide) (by decide)
  have h3 := h2.keep e ds (by decide) (by decide) (by decide)
  have h4 := h3.keep e delta (by decide) (by decide) (by decide)
  let z289 := mid
  have pc289 : z289.rip = base+289 := a.pc
  have f289 := a.fixed
  have sp := a.sp
  have h := a
  have p289 := single289 (s:=z289) (f289.code e) pc289 h.live
  have sp289 : z289.regs.rsp = spot s 848 := sp
  rw [sp289] at p289
  let z297 := op289 z289
  have pc297 : z297.rip = base+297 := by
    change z289.rip+8 = _
    rw [pc289,BitVec.add_assoc];rfl
  have p297 := single297 (s:=z297) (f289.code e) pc297 h.live
  have sp297 : z297.regs.rsp = spot s 848 := sp
  rw [sp297] at p297
  let z305 := op297 z297
  have pc305 : z305.rip = base+305 := by
    change z297.rip+8 = _
    rw [pc297,BitVec.add_assoc];rfl
  have target : z305.rip+2#64+8#64 = base+315 := by rw [pc305,BitVec.add_assoc,BitVec.add_assoc];rfl
  have skip := single305 (s:=z305) (a.fixed.code e) pc305 a.live
    (by rw [target];exact e.codeValid 315 (by decide))
  refine ⟨_,.cons (.body ((p256.trans (p264.trans (p268.trans (p276)))).trans jump))
    (.cons (.copy run) (.cons (.body ((p289.trans (p297)).trans skip)) (.done _))),
    ⟨target,a.live,a.df,a.sp,a.salt,a.ikm,a.dst,a.fixed⟩,h4,data,?_⟩
  intro i hi
  change mid.mem.read _ = _
  rw [delta.payload (k:=904) e.area.stack (by decide) (by decide) (by decide) i hi,
    ds.payload (k:=904) e.area.stack (by decide) (by decide) (by decide) i hi,
    d276.payload (k:=904) e.area.stack (by decide) (by decide) (by decide) i hi,
    d264.payload (k:=904) e.area.stack (by decide) (by decide) (by decide) i hi]

end Quic.HkdfExtract.X86_64
