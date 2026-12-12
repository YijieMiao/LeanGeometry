const fs=require('fs'),vm=require('vm'),assert=require('assert');
class Element{constructor(){this.children=[];this.value='';this.attrs={};this.scrollTop=0}
 replaceChildren(){this.children=[]}append(x){this.children.push(x)}
 setAttribute(k,v){this.attrs[k]=v}querySelector(q){return this.children.find(x=>x.attrs['aria-current']==='true')}
 getBoundingClientRect(){return {top:0}} addEventListener(){}}
const els=Object.fromEntries(['q','scope','status','list','n','title','cite','math','info','detail','current','left','right','ancestors'].map(k=>[k,new Element()]));
els.scope.value='all';
const code=fs.readFileSync(require('path').join(__dirname,'../docs/Dependencies.html'),'utf8').split('<script>')[1].split('</script>')[0];
const context={document:{createElement:()=>new Element(),getElementById:k=>els[k]},location:{hash:''},window:{addEventListener(){}},assert,els};
vm.runInNewContext(code+`
assert.equal(els.list.children.length,275);assert.equal(els.current.textContent,'6.4');
els.scope.value='proof';filter();assert.equal(els.list.children.length,52);
els.status.value='V';filter();assert.equal(els.list.children.length,15);
els.scope.value='all';els.status.value='';els.q.value='same_volume_exponents';filter();assert.equal(els.list.children.length,1);
els.q.value='';assert.equal(db.order.length,498);for(const k of db.order){location.hash='#'+k;render();assert.equal(els.current.textContent,k);assert.equal(els.left.children.length,1+data[k].dependencies.length)}
`,context);
console.log('All 498 selections and filters passed against local DOM test double.');
