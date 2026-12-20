// This file is appended to lower.cpp, replacing its main function.
// The Lean proofs check every result used from this generator.
#include <fstream>
int main(){
  auto a=search::candidate();
  check::Algebra alg(a);
  // Preserve the LF bytes in the two text certificates on Windows as well.
  ofstream basis("parents.txt",ios::binary);
  ofstream wr("children.txt",ios::binary);
  ofstream rows("actions.txt",ios::binary);
  auto put=[&](unsigned c){
    require(c<0xd800,"encoding");
    if(c<128)rows.put(char(c));
    else if(c<2048){rows.put(char(192|(c>>6)));rows.put(char(128|(c&63)));}
    else {
      rows.put(char(224|(c>>12)));
      rows.put(char(128|((c>>6)&63)));
      rows.put(char(128|(c&63)));
    }
  };
  int n=a.size();
  for(int i=n-1;i>=0;--i) {
    auto w=a.words[i];
    basis<<w.size()<<" "<<(i? n-1-alg.prefix[i]:0)<<" "<<(i?int(w.back()):0)<<"\n";
  }
  for(auto p:{&a.R,&a.L}) for(auto& m:*p) {
    for (int i=n-1;i>=0;i--){
      int prev=-1;
      for(auto it=m[i].rbegin();it!=m[i].rend();it++){
        int b=n-1-*it;
        require(prev<b,"sorted positions");
        put(32+b-prev);
        prev=b;
      }
      put(32);
    }
  }
  auto labels=affine::choose(alg);
  for(int k=3;k<=16;k++){
    unordered_map<Word,int> id;
    for(int i=0;i<int(labels[k-1].size());i++)id[labels[k-1][i]]=i;
    for(auto w:labels[k]){
      int parent = k>3?id.at(w.substr(0,k-1)):6*w[0]+w[1];
      wr<<k<<" "<<parent<<" "<<int(w.back())<<"\n";
    }
  }
  wr.close();
  basis.close();
  rows.close();
  return !(wr && basis && rows);
}
